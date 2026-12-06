(** * Matched direct-TLB-hit source and generated Sail data translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessSv39Success
  Sv39Equiv Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivTlbHit Sv39EquivPteBusTrace
  DirectSlotsCompatibility HartTranslationPolicy.


Import Sv39EquivWalkRun.
Open Scope Z_scope.

(** A canonical successful cached Sv39 translation also has the exact direct
    TLB-hit derivation when Sail and the source select the same hit entry. The
    generated translation is shared with the relaxed source result and has no
    page-table-read events. *)
Theorem scalar_sv39_cached_direct_hit_success_agrees bcfg cfg h s rom ram
    vm_access va access priv e sent :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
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
  e ∈ tlb ->
  R_sv39_tlb_hit_entry e sent ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage) = Some sent ->
  tlb_entry_matches_va e asid va = true ->
  tlb_direct_lookup tlb asid va = Some e ->
  pte_is_valid_shape (tlb_pte e) = true ->
  pte_is_leaf (tlb_pte e) = true ->
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros cs tlb vm_priv eff asid pa base size mem Hrel Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hin Hentry Hslot Hmatch Hdirect Hshape Hleaf Hperm.
  destruct (scalar_sv39_cached_success_agrees bcfg cfg h s rom ram vm_access va access
    priv e sent Hrel Hactive Hcanon Hpriv Haccess Hmisa Hsxl Huser Hsse Hpbmt
    Hin Hentry Hslot Hmatch Hshape Hleaf Hperm) as [Hsource (tr & Hrun & Hptw)].
  assert (Hdirect_run :
      translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb)).
  { eapply TransDirect_TlbHitOk; eassumption. }
  split; [exact Hdirect_run|]. split; [exact Hsource|].
  now exists tr.
Qed.
