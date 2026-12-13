(** * Exact PMA bit manipulation from a matched fetch and generated decode *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require riscv_extras.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv XRegBridge PCBridge ClockBridge FenceEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardIntWrite BExtEquiv_Zba BExtEquiv_Zbb BExtEquiv_ZbbUnary BExtEquiv_Zbs.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBitmanip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaIntWrite ScalarAccessBoardControls
  ScalarAccessBoardClockSchedule.

Open Scope Z_scope.

Theorem scalar_exact_board_bitmanip_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (raw : word32) (rs1 rd : reg_id)
    source_insn sail_insn eval tlb' ic txns fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let value := eval h in
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  decode32 raw = Some source_insn ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  R_scalar_bitmanip rs1 rd source_insn sail_insn eval ->
  (forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace) ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (decode32 raw) tlb' ic) (ST.F_Base raw) tlb' fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle sampled mem bus cs priv value h_read
    retired h_final sys_final Hboundary Hvm Hwait Hnone Hkind Hdecode Hmatch Htrace.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  rewrite Hvm in Hsource.
  apply (scalar_exact_board_int_write_from_fetch_with_controls 0x80000000 sys h s step_no
    4 raw source_insn sail_insn (ST.F_Base raw) rd value tlb' ic txns
    Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros before after result td tf te _ Hmisa Hlanding Hdispatch Hgenerated Hexec.
    exact (scalar_sail_base_write_active board mem s before after result step_no raw
      sail_insn td tf te Hdecode Hmisa Hlanding Hdispatch Hgenerated Hexec).
  - intros body Hregs. exact (sail_scalar_execute_bitmanip reject_effects h body
      rs1 rd source_insn sail_insn eval Hkind (R_hart_xregs _ _ Hregs)).
  - intro Hfetch_instr. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch_instr|].
    do 6 right. unfold value. destruct Hkind.
    all: first [left; do 3 eexists; split; reflexivity
      | right; left; do 3 eexists; split; reflexivity
      | right; right; do 2 eexists; split; reflexivity].
Qed.
