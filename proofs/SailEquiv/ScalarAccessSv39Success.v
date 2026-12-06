(** * Checked Sv39 load/store translations at the scalar physical board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv FenceEquiv
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivPteBusTrace Sv39EquivWalkBody Sv39EquivTlbFill
  Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTranslateFault Sv39EquivTlbInvariant
  SailPhysicalBus SailScalarPhysicalBus SailPhysicalBusEmbed SailScalarPhysicalBusEmbed.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_sv39_walk_success_agrees bcfg cfg h s rom ram vm_access va access priv
    txns leaf_level leaf_pte :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (level_of_nat leaf_level) leaf_pte va in
  let tlb' := {[BuildTlbEntry asid (va_vpn va) (level_of_nat leaf_level) leaf_pte
    (ptw_trace_global txns)]} ∪ tlb in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_sv39_tlb_well_formed tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  s_stage_tlb_misses s asid (Sail.zeros' 14) (va_vpn va) ->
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
  sv39_success_walk_reads cfg cs eff vm_access base size va s ram 2 table txns leaf_level leaf_pte ->
  translate_addr cfg cs tlb vm_priv vm_access va txns (TransOk pa tlb') /\
  exists s' tr pte_addr global,
    s' = sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
      (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
      (Z.of_nat leaf_level) global /\
    global = ptw_trace_global txns /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) tr /\
    ptw_read_txns base size tr = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    R_hart (set_tlb h tlb') s' /\
    R_sv39_tlb_well_formed tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs tlb vm_priv eff table asid pa tlb' base size mem
    Hrel Hwf Hactive Hcanon Hpriv Haccess Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads.
  pose proof (R_hart_satp h s Hrel) as Hsatp.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrel)) as Hstatus.
  destruct (sv39_translate_canonical_success_preserves_tlb_on_miss cfg cs tlb vm_priv vm_access
    base size va s ram access priv txns leaf_level leaf_pte Hwf Hactive Hcanon Hpriv Haccess
    Hsatp Hstatus Hmiss Hmisa Hsxl Huser Hsse Hpbmt Hreads)
    as (Hsource & tr & pte_addr & global & Hrun & Htrace & Hglobal & Hwf').
  set (s' := sail_sv39_tlb_fill_regs s asid (Sail.zeros' 14) (va_vpn va)
    (sail_sv39_leaf_ppn leaf_level va leaf_pte) leaf_pte pte_addr ST.PBMT_PMA
    (Z.of_nat leaf_level) global) in *.
  split; [exact Hsource|]. exists s', tr, pte_addr, global.
  split; [reflexivity|]. split; [exact Hglobal|]. split.
  { exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ (s, ram) _ (s', ram) _ Hrun). }
  split; [exact Htrace|]. split.
  { pose proof (proj1 (sail_run_pte_reads_bus_trace base size _ _ _ _ _ _ Hrun)) as Hbus.
    now rewrite Htrace in Hbus. }
  assert (Hframe : forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
  { intros r Hr. unfold s'. apply sail_sv39_tlb_fill_other_register.
    now apply register_beq_false_of_neq. }
  split; [|now split].
  apply R_hart_frame_tlb with (s := s); [|exact Hframe].
  destruct Hrel as [Hpc Hx Hpriv' Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

Theorem scalar_sv39_cached_success_agrees bcfg cfg h s rom ram vm_access va access priv e sent :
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
  pte_is_valid_shape (tlb_pte e) = true ->
  pte_is_leaf (tlb_pte e) = true ->
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros cs tlb vm_priv eff asid pa base size mem Hrel Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hin Hentry Hslot Hmatch Hshape Hleaf Hperm.
  destruct (sv39_translate_cached_success_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv e sent Hactive Hcanon Hpriv Haccess
    (R_hart_satp h s Hrel) (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrel))
    Hmisa Hsxl Huser Hsse Hpbmt Hin Hentry Hslot Hmatch Hshape Hleaf Hperm)
    as (Hsource & tr & Hrun & Htrace).
  split; [exact Hsource|]. exists tr. split; [|exact Htrace].
  exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ (s, ram) _ (s, ram) _ Hrun).
Qed.
