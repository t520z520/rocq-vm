(** * Bare instruction protection faults through the full Sail board boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge PmpEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile FenceEquiv
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardFaultBoundary ScalarAccessBoardTranslationProfile ScalarAccessSourceBoardMacro
  ScalarAccessOrdinaryTrapHandler ScalarAccessBareTranslation ScalarAccessDirectTranslationCache
  ScalarAccessFetchProtectionFault ScalarAccessFetchPmpFault
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** Both the concrete CLINT execute denial and an aligned word PMP denial
    take the ordinary instruction-access trap without a bus transaction. *)
Theorem scalar_sail_board_bare_fetch_protection_fault_macro `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code ExcInstrAccessFault in
  let outcome := HTrap false code pc in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap h false code pc in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active cs priv = false ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (pc = Z_to_bv 64 0x02000000 \/
   (Z.rem (bv_unsigned pc) 4 = 0 /\ bv_unsigned pc + 4 < bv_modulus 64 /\
    pmp_check (csr_pmp cs) priv pc W4 AccFetch = false)) ->
  legalize_epc pc = pc ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome []) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram mem handle bus pc cs priv code outcome delegated vec
    target_priv htrap sys_final Hboundary HS Hwait Hnone Hpaging Hsatp Hbare Hlegal
    Hreason Hepc Hsd Hmachine Hvec Hclock.
  assert (Hsame : set_tlb h (hart_tlb h) = h) by (destruct h; reflexivity).
  assert (Hfetch_op : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h [] (FetchFault ExcInstrAccessFault pc (hart_tlb h)) /\
    bus_txns_step bus [] ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem)
        (ST.F_Error (scalar_address_exception_context (ST.E_Fetch_Access_Fault tt) pc))
        (fetched, mem) trace /\
      R_hart (set_tlb h (hart_tlb h)) fetched /\
      R_scalar_direct_translation_cache (hart_tlb h) fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols.
    pose proof (scalar_paging_registers_from_hart h sampled priv Hrel Hpaging Hsatp) as Hprofile.
    assert (Hfetch :
      fetch_instr_direct cfg h [] (FetchFault ExcInstrAccessFault pc (hart_tlb h)) /\
      exists trace, sail_run handle (Sail.fetch tt) (sampled, mem)
        (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc))
        (sampled, mem) trace /\
        sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)
          = outcome).
    { destruct Hreason as [Hclint | [Halign [Hbounds Hpmp]]].
      - exact (scalar_sail_board_clint_base_fetch_fault ram_size 0 h sampled (sys_rom sys) ram
          Hrel Hprofile Hbare Hlegal Hclint (scalar_board_sv39_pma sampled Hcontrols)).
      - destruct (sail_scalar_translate_bare board cs priv pc (ST.InstructionFetch tt) sampled mem
          Hprofile Hbare eq_refl) as [t_translate Htranslate].
        assert (Hsource : translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc []
          (TransOk pc (hart_tlb h))) by now apply TransDirect_Bare.
        exact (scalar_fetch_aligned_pmp_denial board cfg h sampled sampled (sys_rom sys) ram pc
          (hart_tlb h) [] t_translate Hrel Hrel Hlegal Halign Halign Hbounds Hsource Htranslate Hpmp). }
    destruct Hfetch as (Hsource & trace & Hrun & _).
    split; [exact Hsource|]. split; [constructor|].
    exists sampled, trace. split; [exact Hrun|].
    rewrite Hsame. split; [exact Hrel|]. split; [exact Hcache|].
    intros; reflexivity. }
  pose proof (scalar_sail_board_fetch_fault_macro_from_fetch ram_size sys h s step_no []
    ExcInstrAccessFault (ST.E_Fetch_Access_Fault tt) pc (hart_tlb h)
    Hboundary HS Hwait Hnone ScalarAccessFetch Hfetch_op ltac:(constructor)
    Hepc Hsd Hmachine Hvec Hclock) as Hmacro.
  rewrite Hsame in Hmacro. exact Hmacro.
Qed.
