(** * PMP denial of the low halfword after a paired instruction translation *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv PmpEquiv
  BoundaryOutcomeAgreement JumpAlignment ScalarAccessDirectTranslationCache
  ScalarAccessBoardSplitFetch ScalarAccessBoardLowFetchProtection
  ScalarAccessBoardHighFetchProtection ScalarAccessFetchProtectionFault
  ScalarAccessTranslatedAlignment Sv39EquivPmpScan Sv39EquivWalkBody.

Open Scope Z_scope.

(** This case only needs the post-translation PMP table and register frame.
    The generated memory read reports the same exception whether PMA
    allows the access or takes the PMP priority path. *)
Theorem scalar_board_low_fetch_halfword_pmp_fault ram_size h s fetched rom ram
    pa tlb' walk ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let context := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  R_hart h s ->
  R_hart (set_tlb h tlb') fetched ->
  R_scalar_direct_translation_cache tlb' fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt)
    (pmp_sail_priv priv)) (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (fetched, mem) ttranslate ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = false ->
  fetch_instr_direct cfg h walk (FetchFault ExcInstrAccessFault pc tlb') /\
  exists trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) pc /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv mem handle context Hrel Hhart Hcache Hframe
    Hlegal Hrem HC Hsource Htranslate Hdenial.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Hvirt & _).
  split.
  { apply Fetch_LoFault; [exact Hbit|].
    apply FetchHalf_PmpPmaFault with (pa := pa); [exact Hsource|now left]. }
  assert (Hphys : Z.rem (bv_unsigned pa) 2 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W2).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  destruct (sail_scalar_ifetch2_protection_denied board cs fetched rom ram pa priv
    (R_hart_pmp _ _ Hhart) Hlegal Hphys (or_introl Hdenial)) as [tread Hread].
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  assert (Hpriv' : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv)
    by (now rewrite Hframe by discriminate).
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  destruct (sail_fetch_bytes_early_access_fault board mem s fetched priv pc pc pa
    2 ST.PBMT_PMA ttranslate tread Hpriv Hpriv' Htranslate Hread) as [tbytes Hbytes].
  destruct (sail_scalar_fetch_halfword_error_after_translation board mem s fetched context tbytes
    ltac:(now rewrite Hpc) HC ltac:(now rewrite Hpc)) as [trace Hrun].
  exists trace. split; [exact Hrun|]. split; [reflexivity|].
  exact (conj Hhart (conj Hcache Hframe)).
Qed.
