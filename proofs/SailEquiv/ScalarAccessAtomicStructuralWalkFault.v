(** * Atomic Sv39 faults during a structural page-table walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessDirectTlbLookup ScalarAccessDirectTranslationCache
  ScalarAccessAtomicCachedTranslationFault ScalarAccessOrdinaryTrapHandler
  Sv39Equiv Sv39EquivAtomicPermission Sv39EquivWalkBody Sv39EquivWalkRun
  Sv39EquivTranslateFault Sv39EquivPteRead Sv39TranslateWrapper.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

Definition scalar_atomic_structural_walk_exception_type (access : AccessType) (fault : ST.PTW_Error)
    : ST.ExceptionType :=
  match fault with
  | ST.PTW_No_Access _ =>
      match access with
      | AccFetch => ST.E_Fetch_Access_Fault tt
      | AccLoad => ST.E_Load_Access_Fault tt
      | AccStore | AccAMO => ST.E_SAMO_Access_Fault tt
      end
  | _ => scalar_atomic_cached_page_fault_type access
  end.

Lemma scalar_atomic_structural_walk_exception_agrees access fault :
  scalar_address_exception (sv39_walk_exception access fault)
    (scalar_atomic_structural_walk_exception_type access fault).
Proof. destruct access, fault; constructor. Qed.

Local Lemma scalar_atomic_structural_walk_exception_context cfg cs base size va s ram level table txns fault
    vm_access access :
  sv39_fault_walk_reads cfg cs base size va s ram level table txns fault ->
  sv39_atomic_permission_access vm_access access ->
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
  ST.returnM (scalar_address_exception_context (scalar_atomic_structural_walk_exception_type vm_access fault) va).
Proof.
  intros Hwalk Haccess.
  assert (Hextend : @Sail.zero_extend' 64 64 va = va).
  { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
  destruct (Sv39EquivTranslateFault.s_stage_walk_fault_kind _ _ _ _ _ _ _ _ _ _ _ Hwalk)
    as [-> | [-> | [-> | ->]]];
    destruct Haccess;
    lazymatch goal with
    | |- _ = ST.returnM (scalar_address_exception_context ?exception va) =>
        change (ST.returnM (scalar_address_exception_context exception (@Sail.zero_extend' 64 64 va)) =
          ST.returnM (scalar_address_exception_context exception va));
        now rewrite Hextend
    end.
Qed.

(** The direct cache miss selects the same walk as Sail. Structural walk
    faults carry the original virtual address while preserving registers,
    the direct TLB, and RAM. Their physical trace projects to the walk. *)
Theorem scalar_sv39_atomic_structural_fault_from_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv walk fault :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let exc := sv39_walk_exception vm_access fault in
  let ctx := scalar_address_exception_context (scalar_atomic_structural_walk_exception_type vm_access fault) va in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  tlb_direct_lookup tlb asid va = None ->
  sv39_fault_walk_reads cfg cs base size va s ram 2 table walk fault ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va walk (TransFault exc) /\
  scalar_address_exception exc (scalar_atomic_structural_walk_exception_type vm_access fault) /\
  exists trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Err (ctx, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = walk.
Proof.
  intros cs tlb vm_priv eff asid base size mem table exc ctx Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hwalk.
  pose proof (R_hart_satp h s Hrel) as Hsatp.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus.
  destruct (sv39_fault_walk_entry_agrees cfg cs eff vm_access base size va s ram 2 table walk fault
    access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
    ltac:(lia) Hsse Hpbmt Hwalk) as (Hsource & twalk & Hwalk_run & Hwalk_trace).
  split.
  { apply TransDirect_PtwFault; [exact Hactive | exact Hcanon | exact Hlookup |].
    pose proof (sail_satp_ppn_eq (csr_satp cs)) as Hppn.
    unfold to_sail_word in Hppn. unfold table in Hsource.
    now rewrite Hppn in Hsource. }
  split; [apply scalar_atomic_structural_walk_exception_agrees|].
  destruct Hcache as [_ Hslots Hcovers Hunique Hpure].
  pose proof (proj1 (scalar_direct_tlb_miss_iff_sail_miss tlb s asid va
    Hslots Hcovers Hunique Hpure) Hlookup) as Hmiss.
  destruct (s_stage_tlb_misses_run base size s ram asid (Sail.zeros' 14) (va_vpn va) Hmiss)
    as (tlookup & Hlookup_run & Hlookup_trace).
  destruct (s_stage_miss_event_run base size s ram) as (tevent & Hevent & Hevent_trace).
  pose proof (sail_translate_tlb_miss_sv39_fault base size asid (Sail.zeros' 14) table (va_vpn va)
    access priv (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
    s ram fault twalk Hwalk_run) as Hmiss_run.
  pose proof (s_stage_translate_from_miss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hlookup_run Hevent Hmiss_run) as Htranslate.
  pose proof (scalar_atomic_structural_walk_exception_context cfg cs base size va s ram 2 table walk fault
    vm_access access Hwalk Haccess) as Hctx.
  destruct (ScalarAccessAtomicCachedTranslationFault.sail_sv39_translateAddr_atomic_fault_from_translate
    cs eff base size va s ram access priv fault ctx _ Hactive Hcanon Hpriv Hsatp Hstatus
    Hmisa Hsxl Huser vm_access Haccess Htranslate Hctx) as (trace & Hrun & Htrace).
  exists trace. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - now rewrite Htrace, !ptw_read_txns_app, Hlookup_trace, Hevent_trace, Hwalk_trace.
Qed.
