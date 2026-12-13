(** * Low-half instruction translation faults on the scalar Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchExceptionContext ScalarAccessOrdinaryTrapHandler SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge HartStateEquiv
  PmpEquiv FetchWordAgreement SailFetchControl BoundaryOutcomeAgreement
  JumpAlignment RvcFetchPhysical2 ScalarAccessPmaRangeComposition
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSourceFaultDenial ScalarAccessBoardSourceTranslationFault
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarPagingProfilePreservation SatpModePreservation MemComposition.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Lemma sail_scalar_fetch_bytes_translation_fault board mem start addr width s context tr :
  let handle := sail_scalar_physical_effects board in
  let priv := ST.register_lookup sail_priv_reg s in
  sail_run handle (Sail.translateAddr (ST.Virtaddr addr) (ST.InstructionFetch tt) priv)
    (s, mem) (Values.Err (context, tt)) (s, mem) tr ->
  exists trace, sail_run handle (Sail.fetch_bytes start addr width)
    (s, mem) (ST.FetchBytes_Exception (width := width) context) (s, mem) trace.
Proof.
  intros handle priv Htranslate.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) priv)
    (s, mem) priv (s, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  eexists. unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Heff |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Htranslate |].
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

Lemma sail_scalar_fetch_aligned_error_from_bytes board mem s fetched context tr :
  let handle := sail_scalar_physical_effects board in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Exception (width := 4) context) (fetched, mem) tr ->
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) trace.
Proof.
  intros handle pc Hrem Hread.
  destruct (FetchWordAgreement.aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return, mr_bind_returnm.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread | constructor].
Qed.

Theorem sail_scalar_fetch_halfword_error_from_bytes board mem s context t_bytes :
  let pc := sail_pc s in
  let handle := sail_scalar_physical_effects board in
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  sail_run handle (Sail.fetch_bytes pc pc 2) (s, mem)
    (ST.FetchBytes_Exception (width := 2) context) (s, mem) t_bytes ->
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (s, mem) trace.
Proof.
  intros pc handle Hrem Hcm Hread.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (_ & Hb0 & Hb1 & Halign).
  destruct (sail_zca_check_runs reject_effects s Hcm) as (tz & Hz).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [scalar_fetch_reject_extra | exact Hzca |].
  cbn beta iota zeta. change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta.
  constructor.
Qed.

Lemma scalar_fetch_fault_context_outcome fault ctx (va : vaddr) :
  Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccFetch fault)) ->
  ST.ExceptionContext_excinfo ctx = va ->
  sail_exception_outcome ctx =
    HTrap false (exception_code (sv39_walk_exception AccFetch fault)) va.
Proof.
  intros Hcode Hva. unfold sail_exception_outcome. rewrite Hva.
  destruct (ST.ExceptionContext_trap ctx) eqn:Htrap.
  all: repeat match goal with
    | u : unit |- _ => destruct u
    | u : ST.breakpoint_cause |- _ => destruct u
    | u : ST.ext_exc_type |- _ => destruct u
    end.
  all: destruct fault; try reflexivity.
  all: apply (f_equal (@bv_unsigned 6%N)) in Hcode; vm_compute in Hcode; discriminate Hcode.
Qed.

Theorem scalar_sail_board_low_fetch_translation_fault ram_size hid h s rom ram txns exc :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/
    (Z.rem (bv_unsigned pc) 4 = 2 /\ sail_misa_c_enabled s)) ->
  translate_addr_direct cfg cs tlb priv AccFetch pc txns (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram ->
  fetch_instr_direct cfg h txns (FetchFault exc pc tlb) /\
  exists trace context,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error context) (s, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code exc) pc /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception pc).
Proof.
  intros board cfg pc cs priv tlb mem Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Hreflect Halign Hsource Hbus.
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4.
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    destruct Halign as [-> | [-> _]]; reflexivity. }
  split.
  { apply Fetch_LoFault; [exact Hbit|]. now apply FetchHalf_TransFault. }
  destruct (scalar_sail_board_source_translation_fault ram_size hid h s rom ram AccFetch pc
    txns exc Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermFetch Hreflect Hsource Hbus)
    as (t_translate & context & fault & Htranslate & Htrace & Hcause & Hva & _ & Hfault & Hshape).
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hrel). unfold priv. now destruct (hart_priv h). }
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hfetch_run : exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error context) (s, mem) trace).
  { destruct Halign as [Hrem | [Hrem Hc]].
    - destruct (sail_scalar_fetch_bytes_translation_fault board mem pc pc 4 s context t_translate
        ltac:(now rewrite Hpriv)) as (t_bytes & Hbytes).
      exact (sail_scalar_fetch_aligned_error_from_bytes board mem s s context t_bytes
        ltac:(now rewrite Hpc) ltac:(now rewrite Hpc)).
    - destruct (sail_scalar_fetch_bytes_translation_fault board mem pc pc 2 s context t_translate
        ltac:(now rewrite Hpriv)) as (t_bytes & Hbytes).
      exact (sail_scalar_fetch_halfword_error_from_bytes board mem s context t_bytes
        ltac:(now rewrite Hpc) Hc ltac:(now rewrite Hpc)). }
  destruct Hfetch_run as (trace & Hfetch).
  exists trace, context. split; [exact Hfetch|].
  rewrite <- Hfault in Hcause |- *. split.
  - now apply scalar_fetch_fault_context_outcome.
  - exact (scalar_sv39_fetch_context_kind fault context pc Hshape Hcause).
Qed.

Lemma sail_scalar_run_hart_active_fetch_fault board mem s fetched step_no context
    reentrant t_dispatch t_reenter t_fetch :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) t_fetch ->
  exists trace, sail_run handle (Sail.run_hart_active step_no)
    (s, mem) (ST.Step_Fetch_Failure context) (fetched, mem) trace.
Proof.
  intros handle Hdispatch Hreenter Hfetch.
  unfold Sail.run_hart_active. eexists.
  scalar_fetch_one_reg.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hdispatch |].
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_fetch_one_reg. scalar_fetch_one_reg. unfold Sail.inVirtualPrivilege.
  scalar_fetch_one_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hreenter |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hfetch | constructor].
Qed.
