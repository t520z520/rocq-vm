(** * Clocked board execution of base ALU instructions after any matched fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome
  BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  FenceEquiv LrScEquiv WfiBoundary DecodedBaseALU RvcBaseHalfwordFamilies
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundary ScalarAccessBoardControls
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardTranslationProfile
  ScalarAccessBoardIntWrite ScalarAccessBoardClockedIntWrite
  ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_base_alu_clocked_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (c : BaseALU) rd raw tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let handle := sail_scalar_physical_effects board in
  let h_final := set_sbuf (retire_base_alu h c rd tlb' ic 4) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  raw = encode_base_alu c rd ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_reservation_boundary sys_final h_final final /\
    R_wfi_boundary h_final final.
Proof.
  intros board cfg irqs mtime ram mem bus handle h_final sys_final
    Hprofile Hwait Hnone Hraw Hfetch Htrace.
  destruct (encode_base_alu_decode c rd) as [Hvm Hsail].
  rewrite <- Hraw in Hvm, Hsail.
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_base_alu c rd) fetched trace).
  { intros fetched _. rewrite Hsail. exists []. constructor. }
  assert (Hsource_step :
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_base_alu h c rd tlb' ic 4)).
  { intro Hsource. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hsource|].
    destruct c; cbn [vm_base_alu base_alu_value].
    - left. do 3 eexists. now split.
    - right; left. do 3 eexists. now split.
    - right; right; right; left. do 3 eexists. now split.
    - left. do 3 eexists. now split.
    - right; right; left. do 3 eexists. now split.
    - right; right; left. do 3 eexists. now split. }
  exact (scalar_sail_board_clocked_base_write_from_fetch ram_size sys h s step_no raw
    (vm_base_alu c rd) (sail_base_alu c rd) rd (base_alu_value c h) tlb' ic txns
    Hprofile Hwait Hnone Hvm Hfetch Hdecode
    (fun body Hb => execute_base_alu_body reject_effects c h body rd (R_hart_xregs _ _ Hb)) Hsource_step Htrace).
Qed.
