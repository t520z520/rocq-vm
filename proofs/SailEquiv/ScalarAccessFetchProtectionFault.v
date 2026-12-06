(** * Early instruction fetch protection faults at a word-aligned PC *)
From Stdlib Require Import List ZArith Lia String.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Instances Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed PCBridge ClockBridge HartStateEquiv PmpEquiv
  BoundaryOutcomeAgreement ScalarAccessBareTranslation ScalarAccessPaging
  ScalarAccessBoardLowFetchFault ScalarAccessSailPmaFault ScalarAccessPmpScan
  ScalarFetchPma Sv39EquivPmpScan SailIrqUpdate ScalarAccessBootPma.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations.
Open Scope Z_scope.

Local Ltac fetch_reject_extra :=
  intros T ex st; destruct st as [registers memory]; reflexivity.

Local Ltac fetch_one_reg :=
  eapply run_lift_then_catch;
    [fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Definition sail_fetch_pma_denied s (pa : paddr) width : Prop :=
  match Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) width with
  | None => True
  | Some selected => ST.PMA_executable (ST.PMA_Region_attributes selected) = false
  end.

Lemma sail_instruction_pma_check_denied board mem s (pa : paddr) width :
  sail_fetch_pma_denied s pa width ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.InstructionFetch tt) ST.PBMT_PMA false)
    (s, mem) (Values.Err (ST.E_Fetch_Access_Fault tt)) (s, mem) tr.
Proof.
  unfold sail_fetch_pma_denied. intro Hdenied.
  eexists. unfold Sail.pmaCheck. fetch_one_reg.
  destruct (Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width) as [selected|] eqn:Hselected.
  - destruct selected as [rbase rsize attrs rdtb].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hdenied.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite Hdenied. cbn [ST.not Sail.get_config_print_pma].
    cbn [Sail.accessFaultFromAccessType]. rewrite mr_lift_return, mr_bind_return.
    constructor.
  - cbn [Sail.accessFaultFromAccessType]. rewrite mr_lift_return, mr_bind_return.
    constructor.
Qed.

Lemma sail_instruction_pma_denial_from_table cfg s (pa : paddr) width :
  Forall2 R_scalar_fetch_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  pma_check_range cfg pa width AccFetch false false = None ->
  sail_fetch_pma_denied s pa width.
Proof.
  intros Htable Hwidth Hbounds Hvalid Hdenied.
  pose proof (sail_scalar_fetch_pma_lookup_agrees _ _ pa width Htable Hwidth Hbounds)
    as Hlookup.
  unfold pma_check_range in Hdenied. rewrite Hvalid in Hdenied.
  unfold sail_fetch_pma_denied.
  destruct (lookup_pma (cfg_regions cfg) pa width) as [attrs|];
    destruct (Sail.matching_pma_region _ (ST.Physaddr pa) width) as [selected|];
    try contradiction; [|exact I].
  rewrite Hlookup. now destruct (pma_executable attrs).
Qed.

Lemma sail_mem_read_ifetch_denied_from_checked board s mem pa width pbmt priv e tr :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.checked_mem_read (ST.InstructionFetch tt)
    pbmt priv pa width false false false false)
    (s, mem) (Values.Err (pa, e)) (s, mem) tr ->
  exists trace, sail_run handle (Sail.mem_read (ST.InstructionFetch tt)
    pbmt priv pa width false false false)
    (s, mem) (Values.Err (pa, e)) (s, mem) trace.
Proof.
  intros handle Hchecked.
  unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply bind_exists.
  - eapply bind_exists.
    + eexists. exact Hchecked.
    + cbn [Sail.mem_exception_callback]. eexists. constructor.
  - eexists. constructor.
Qed.

Lemma sail_mem_read_ifetch_early_denial board s mem pa width pbmt priv e tr :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt)
    pbmt priv pa width false) (s, mem) (Values.Err e) (s, mem) tr ->
  exists trace, sail_run handle (Sail.mem_read (ST.InstructionFetch tt)
    pbmt priv pa width false false false)
    (s, mem) (Values.Err (pa, e)) (s, mem) trace.
Proof.
  intros handle Hcheck.
  apply (sail_mem_read_ifetch_denied_from_checked board s mem pa width pbmt priv e (tr ++ [])).
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Hcheck | constructor].
Qed.

Lemma sail_fetch_bytes_early_access_fault board mem s fetched priv (start pc : vaddr) (pa : paddr)
    width pbmt t_translate t_read :
  let handle := sail_scalar_physical_effects board in
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt)
    (pmp_sail_priv priv)) (s, mem)
    (Values.Ok (ST.Physaddr pa, pbmt, tt)) (fetched, mem) t_translate ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt (pmp_sail_priv priv)
    (ST.Physaddr pa) width false false false)
    (fetched, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (fetched, mem) t_read ->
  exists trace, sail_run handle (Sail.fetch_bytes start pc width) (s, mem)
    (ST.FetchBytes_Exception (width := width)
      (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)) (fetched, mem) trace.
Proof.
  intros handle Hpriv Hpriv' Htranslate Hread.
  unfold sail_priv_reg in Hpriv, Hpriv'.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) (pmp_sail_priv priv))
    (s, mem) (pmp_sail_priv priv) (s, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  assert (Heq : Instances.generic_eq (EqDecision0 := ST.Decidable_eq_physaddr) (ST.Physaddr pa) (ST.Physaddr pa) = true).
  { unfold Instances.generic_eq. apply bool_decide_eq_true. reflexivity. }
  assert (Hcontext : exists trace,
    sail_run handle (Sail.exception_context (ST.E_Fetch_Access_Fault tt) pc)
      (fetched, mem) (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc)
      (fetched, mem) trace).
  { unfold Sail.exception_context, Sail.inVirtualPrivilege.
    eexists. econstructor; [reflexivity |].
    cbn beta iota zeta. rewrite Hpriv'. destruct priv; constructor. }
  destruct Hcontext as [t_context Hcontext].
  eexists. unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return. fetch_one_reg. fetch_one_reg.
  rewrite Hpriv.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Heff |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Htranslate |].
  cbn beta iota zeta. rewrite mr_bind_return. cbn beta iota zeta.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Hread |].
  cbn beta iota zeta. rewrite Heq.
  change (ST.Defs.assert_exp (E := ST.exception) true "postlude/fetch.sail:51.30-51.31"%string) with (ST.returnM tt).
  rewrite mr_lift_return, mr_seq_return.
  eapply run_lift_then_catch; [fetch_reject_extra | exact Hcontext | constructor].
Qed.

(** The generated PMA/PMP check reaches the architectural fetch exception
    before any instruction data request. The source has only its translation
    transactions in the corresponding failed instruction fetch. *)
Theorem scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' txns t_translate :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_hart h fetched ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc txns (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (fetched, mem) t_translate ->
  (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/
    pma_check_access cfg pa W2 AccFetch false false = None) ->
  sail_fetch_pma_denied fetched pa 4 ->
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault pc tlb') /\
  let ctx := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error ctx) (fetched, mem) trace /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcInstrAccessFault) pc.
Proof.
  intros pc cs priv mem handle Hrel Hfetched Hlegal Halign Hsource Htranslate Hdenial Hpa.
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4.
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
    rewrite Halign. reflexivity. }
  split.
  { apply Fetch_LoFault; [exact Hbit|].
    now apply FetchHalf_PmpPmaFault with (pa := pa). }
  destruct (sail_instruction_pma_check_denied board mem fetched pa 4 Hpa) as [t_pma Hpma].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs fetched ram pa 4 priv AccFetch
    (R_hart_pmp _ _ Hfetched) Hlegal ltac:(change (0 <= 4 < 18446744073709551616); lia))
    as [t_pmp Hpmp].
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4
    (ST.InstructionFetch tt) (pmp_sail_priv priv)) (fetched, mem)
    (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W4 AccFetch))
    (fetched, mem) t_pmp) in Hpmp.
  pose proof (sail_pma_fault_checks_pmp _ _ _ _ _ _ _ _ _ _
    _ _ _ _ Hpma Hpmp) as Hchecks.
  assert (Hfault : (match scalar_pmp_result AccFetch
      (pmp_check (csr_pmp cs) priv pa W4 AccFetch) with
    | Some e => e | None => ST.E_Fetch_Access_Fault tt
    end) = ST.E_Fetch_Access_Fault tt).
  { destruct (pmp_check (csr_pmp cs) priv pa W4 AccFetch); reflexivity. }
  rewrite Hfault in Hchecks.
  destruct (sail_mem_read_ifetch_early_denial board fetched mem (ST.Physaddr pa) 4 ST.PBMT_PMA
    (pmp_sail_priv priv) _ _ Hchecks) as [t_read Hread].
  assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hrel). unfold priv. now destruct (hart_priv h). }
  assert (Hpriv' : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hfetched). unfold priv. now destruct (hart_priv h). }
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  destruct (sail_fetch_bytes_early_access_fault board mem s fetched priv pc pc pa 4
    ST.PBMT_PMA t_translate t_read Hpriv Hpriv' Htranslate Hread) as [t_bytes Hbytes].
  destruct (sail_scalar_fetch_aligned_error_from_bytes board mem s fetched
    (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc) t_bytes
    ltac:(rewrite Hpc; assumption) ltac:(rewrite Hpc; exact Hbytes)) as [trace Hfetch].
  exists trace.
  split; [exact Hfetch | reflexivity].
Qed.

(** In Bare mode the two protection denials follow from their source
    widths and the related PMA table. There is no source bus transaction. *)
Corollary scalar_bare_fetch_aligned_pma_fault board cfg h s rom ram :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  paddr_valid pc = true ->
  Forall2 R_scalar_fetch_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) ->
  pma_check_access cfg pc W2 AccFetch false false = None ->
  pma_check_access cfg pc W4 AccFetch false false = None ->
  fetch_instr_direct cfg h [] (FetchFault ExcInstrAccessFault pc (hart_tlb h)) /\
  let ctx := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error ctx) (s, mem) trace /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcInstrAccessFault) pc.
Proof.
  intros pc cs priv mem Hrel Hprofile Hbare Hlegal Halign Hvalid Htable Hhalf Hword.
  destruct (sail_scalar_translate_bare board cs priv pc (ST.InstructionFetch tt) s mem
    Hprofile Hbare eq_refl) as [t_translate Htranslate].
  apply (scalar_fetch_aligned_early_pma_fault board cfg h s s rom ram pc (hart_tlb h) []
    t_translate Hrel Hrel Hlegal Halign); try assumption.
  - now apply TransDirect_Bare.
  - now right.
  - unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
    change (bv_unsigned pc < 72057594037927936) in Hvalid.
    eapply sail_instruction_pma_denial_from_table; try eassumption.
    + lia.
    + change (bv_unsigned pc + 4 < 18446744073709551616). lia.
    + unfold paddr_valid. now apply bool_decide_true.
Qed.

(** The CLINT base is mapped as MMIO in both configurations and it is an
    actual executable-fetch fault in Bare mode, regardless of PMP grant. *)
Corollary scalar_sail_board_clint_base_fetch_fault ram_size hid h s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pc = Z_to_bv 64 0x02000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  fetch_instr_direct cfg h [] (FetchFault ExcInstrAccessFault pc (hart_tlb h)) /\
  let ctx := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error ctx) (s, mem) trace /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcInstrAccessFault) pc.
Proof.
  intros board cfg pc cs priv mem Hrel Hprofile Hbare Hlegal Hpc Htable.
  destruct (sail_scalar_translate_bare board cs priv pc (ST.InstructionFetch tt) s mem
    Hprofile Hbare eq_refl) as [t_translate Htranslate].
  apply (scalar_fetch_aligned_early_pma_fault board cfg h s s rom ram pc (hart_tlb h) []
    t_translate Hrel Hrel Hlegal); try assumption.
  - change (Z.rem (bv_unsigned pc) 4 = 0). rewrite Hpc. vm_compute. reflexivity.
  - now apply TransDirect_Bare.
  - right. rewrite Hpc. vm_compute. reflexivity.
  - unfold sail_fetch_pma_denied. rewrite Hpc, Htable. vm_compute. reflexivity.
Qed.
