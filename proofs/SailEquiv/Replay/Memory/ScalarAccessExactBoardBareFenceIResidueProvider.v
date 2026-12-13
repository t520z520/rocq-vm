(** Single FENCE.I round provider for aligned and residue-two PCs.
    Only the fetch callback branches; both paths enter the checked common
    generated FENCE.I forward round. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFenceIForwardRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIDecodeCompleteFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIFieldsDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIEncoding.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRegisterSuccessorFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
Import ListNotations.
Open Scope Z_scope.

Local Definition fencei_both_board := sail_rva20s64_board_config 0x80000000.
Local Definition fencei_both_cfg := board_to_platform_cfg fencei_both_board 0.
Local Definition fencei_both_handle := sail_scalar_physical_effects fencei_both_board.
Local Definition fencei_both_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition fencei_both_bus :=
  ram_bus_step (vb_ram_base fencei_both_board) (vb_ram_size fencei_both_board).
Local Definition fencei_both_txns sys h := fetch32_txns (sys_ram sys) (hart_pc h).
Local Definition fencei_both_retired h tlb :=
  set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
    (bv_add_Z (hart_pc h) 4)) [].
Local Definition fencei_both_tick h sys :=
  scalar_source_board_tick (scalar_source_board h sys (sys_ram sys)).
Local Definition fencei_both_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs fencei_both_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Local Lemma scalar_bare_fencei_raw_low_bits raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3.
Proof.
  intro Hdecode.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw)
    Hdecode) as Hfields.
  set (imm := bv_extract 20 12 raw).
  set (rs1 := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  change (raw = scalar_fencei_fields_word imm rs1 rd) in Hfields.
  rewrite Hfields.
  destruct (scalar_fencei_fields_projections imm rs1 rd) as [Hop _].
  rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)), Hop.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Definition scalar_bare_fencei_residue_head
    (ram : RamState) (pmp : PmpState) (pc : paddr) (raw : word32) : Prop :=
  decode32 raw = Some I_FenceI /\ ram_word32 ram pc = raw /\
  ((Z.rem (bv_unsigned pc) 4 = 0 /\
    range_contains (vb_ram_base fencei_both_board) (vb_ram_size fencei_both_board)
      pc W4 = true /\
    pmp_check pmp PrivM pc W4 AccFetch = true) \/
   (Z.rem (bv_unsigned pc) 4 = 2 /\
    range_contains (vb_ram_base fencei_both_board) (vb_ram_size fencei_both_board)
      pc W2 = true /\
    range_contains (vb_ram_base fencei_both_board) (vb_ram_size fencei_both_board)
      (bv_add_Z pc 2) W2 = true /\
    pmp_check pmp PrivM pc W2 AccFetch = true /\
    pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true)).

Definition scalar_bare_fencei_residue_round_provider
    `{FO : FloatOps} (initial_ram : RamState) disk sectors : Prop :=
  forall sys h s n raw,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    scalar_bare_fencei_source_ready h ->
    scalar_bare_fencei_residue_head (sys_ram sys) (csr_pmp (hart_csr h))
      (hart_pc h) raw ->
    exists h' sys' final trace observation,
      hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      scalar_bare_fencei_source_ready h' /\
      sys_ram sys' = sys_ram sys /\
      fencei_both_memory sys' = fencei_both_memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors
        (fencei_both_input sys n) sys h s false sys' h' final trace observation /\
      sail_macro_step fencei_both_handle n false (fun _ => true) s
        (fencei_both_memory sys) false final (fencei_both_memory sys') trace.

Section BothResidues.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_bare_fencei_both_residues_provider :
  scalar_bare_fencei_residue_round_provider initial_ram disk sectors.
Proof.
  intros sys h s n raw Hinv Hready Hhead.
  destruct Hhead as (Hdecode_raw & Hword & Hgeometry).
  assert (Hdecode : decode32 (ram_word32 (sys_ram sys) (hart_pc h)) = Some I_FenceI).
  { rewrite Hword. exact Hdecode_raw. }
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  assert (Hlow : bv_extract 0 2 (ram_word32 (sys_ram sys) (hart_pc h)) = Z_to_bv 2 3).
  { exact (scalar_bare_fencei_raw_low_bits _ Hdecode). }
  set (rawword := ram_word32 (sys_ram sys) (hart_pc h)).
  change (decode32 rawword = Some I_FenceI) in Hdecode.
  set (txns := fetch32_txns (sys_ram sys) (hart_pc h)).
  set (tlb := hart_tlb h).
  set (ic := icache_insert_half
    (icache_insert_half (hart_icache h) (hart_pc h)
      (ram_half (sys_ram sys) (hart_pc h)))
    (bv_add_Z (hart_pc h) 2) (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  assert (Hfetch_callback : forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct fencei_both_cfg h txns
        (FetchOk 4 rawword (Some I_FenceI) tlb ic) /\
      bus_txns_step fencei_both_bus txns (sys_ram sys) (sys_ram sys) /\
      exists fetched ftrace,
        sail_run fencei_both_handle (Sail.fetch tt)
          (sampled, fencei_both_memory sys) (ST.F_Base rawword)
          (fetched, fencei_both_memory sys) ftrace /\
        R_scalar_direct_translation_cache tlb fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols Hmisa.
    destruct Hgeometry as [Haligned | Hsplit].
    + destruct Haligned as (Hrem & Hrange & Hpmp).
      destruct (scalar_exact_board_bare_aligned_fetch_callback sys h
        Hcoherent Hpriv Hbare Hlegal Hrem Hrange Hpmp Hlow sampled Hrel Hcache Hcontrols)
        as (Hsource & Hbus & _ & fetched & tf & Hrun & _ & Hcache' & Hframe).
      change (fetch_instr_direct fencei_both_cfg h txns
        (FetchOk 4 rawword (decode32 rawword) tlb ic)) in Hsource.
      rewrite Hdecode in Hsource.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, tf. exact (conj Hrun (conj Hcache' Hframe)).
    + destruct Hsplit as (Hrem & Hlo_range & Hhi_range & Hlo_pmp & Hhi_pmp).
      assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
      { apply ram_word32_not_compressed. exact Hlow. }
      assert (HC : sail_misa_c_enabled sampled).
      { unfold sail_misa_c_enabled.
        change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
        rewrite Hmisa.
        pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa0.
        rewrite Hmisa0. apply bv_eq. vm_compute. reflexivity. }
      destruct (scalar_exact_board_bare_residue_two_fetch_callback sys h
        Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hlo_range Hhi_range Hlo_pmp Hhi_pmp
        sampled Hrel Hcache Hcontrols HC)
        as (Hsource & Hbus & _ & fetched & tf & Hrun & _ & Hcache' & Hframe).
      change (fetch_instr_direct fencei_both_cfg h txns
        (FetchOk 4 rawword (decode32 rawword) tlb ic)) in Hsource.
      rewrite Hdecode in Hsource.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, tf. exact (conj Hrun (conj Hcache' Hframe)). }
  assert (Hsafe : Forall scalar_ram_load_store_success txns).
  { unfold txns, fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_bare_fencei_forward_round
      initial_ram disk sectors sys h s n tlb ic
      (conj Hreach (conj Hcoherent Hboundary))
      (conj Hwait (conj Hpriv (conj Hmie Hlegal))) Hdecode Hfetch_callback Hsafe)
    as (fetched & t_fetch & paired_trace & Hpc & Hsource & Hfetch_run & Hmacro
      & Houtcome & Hrelated & Hclock & Hinv' & Hready_after & Hcontrols & Hmmio
      & Hicache & Hdet).
  set (h' := fencei_both_retired h tlb).
  set (sys' := fencei_both_tick h' sys).
  set (final := tick_clock_state (successful_try_step_state
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))).
  set (observation := mkHartMacroObservation HRetired txns).
  exists h', sys', final, paired_trace, observation.
  split; [exact Hpc|].
  split.
  - change (csr_pmp (hart_csr h') = csr_pmp (hart_csr h)).
    unfold h', fencei_both_retired.
    cbn [set_sbuf retire_to set_icache set_tlb set_pc set_csr
      bump_counters bump_counters_with set_counters]. reflexivity.
  - split; [exact Hready_after|].
    split; [reflexivity|]. split; [reflexivity|].
    split.
    + constructor; [exact Hsource|exact Houtcome|exact Hclock|exact Hinv'|exact Hcontrols].
    + change (sail_macro_step fencei_both_handle n false (fun _ => true) s
        (fencei_both_memory sys) false final (fencei_both_memory sys') paired_trace).
      unfold sys', fencei_both_memory.
      cbn [fencei_both_tick scalar_source_board_tick scalar_source_board]. exact Hmacro.
Qed.

End BothResidues.
