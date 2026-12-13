From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile FenceEquiv.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVM.Base Require Import Platform.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks RvcBaseHalfwordFamilies DecodedBaseALU.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv ICacheBoundary JumpAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluForwardRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.
Import ListNotations.
Open Scope Z_scope.

(** The BaseALU adapters call the forward theorem, not the linear existential
    provider: the schedule needs the exact successor hart so later branch
    predicates see the newly written registers. *)
Theorem scalar_exact_board_reset_basealu_forward_round_at `{FloatOps}
    initial_ram disk sectors sys h s n op rd :
  reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
    (ResetComputeBaseAlu op rd).
Proof.
  intros Hinv Hready Hhead.
  cbn [reset_branch_compute_head] in Hhead.
  destruct Hhead as (Hword & Hgeometry).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  assert (Hraw : raw = encode_base_alu op rd) by (unfold raw; exact Hword).
  assert (Hdecode : decode32 raw = Some (vm_base_alu op rd)).
  { rewrite Hraw. apply (proj1 (encode_base_alu_decode op rd)). }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { exact (proj1 (proj2 Hinv)). }
  set (ic1 := icache_insert_half (hart_icache h) (hart_pc h)
      (ram_half (sys_ram sys) (hart_pc h))).
  set (ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
      (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  assert (Hfetch_callback : forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct (board_to_platform_cfg reset_adapter_board 0) h
        (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (Some (vm_base_alu op rd)) (hart_tlb h) ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base reset_adapter_board)
        (vb_ram_size reset_adapter_board))
        (fetch32_txns (sys_ram sys) (hart_pc h)) (sys_ram sys) (sys_ram sys) /\
      exists fetched ftrace,
        sail_run (sail_scalar_physical_effects reset_adapter_board) (Sail.fetch tt)
          (sampled, reset_adapter_memory sys) (ST.F_Base raw)
          (fetched, reset_adapter_memory sys) ftrace /\
        R_scalar_direct_translation_cache (hart_tlb h) fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols Hmisa.
    destruct Hgeometry as [ (Hrem & Hrange & Hpmp) |
        (Hrem & Hrange0 & Hrange1 & Hpmp0 & Hpmp1) ].
    - assert (Hlow : bv_extract 0 2 raw = Z_to_bv 2 3).
      { rewrite Hraw. apply encode_base_alu_low_two. }
      assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
      { rewrite Hpriv. reflexivity. }
      destruct (scalar_exact_board_bare_aligned_fetch_callback sys h
          Hcoherent Hpriv Hbare Hlegal Hrem Hrange Hpmp Hlow
          sampled Hrel Hcache Hcontrols)
        as (Hsource & Hbus & _ & fetched & ftrace & Hfetch & _ & Hfetchcache & Hframe).
      change (fetch_instr_direct (board_to_platform_cfg reset_adapter_board 0) h
        (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
      rewrite Hdecode in Hsource.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, ftrace. exact (conj Hfetch (conj Hfetchcache Hframe)).
    - assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
      { exact (ram_base_alu_not_compressed _ _ op rd Hword). }
      assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
      { rewrite Hpriv. reflexivity. }
      assert (HC : sail_misa_c_enabled sampled).
      { assert (Hb : R_scalar_exact_board_boundary 0x80000000 sys h s).
        { exact (proj2 (proj2 Hinv)). }
        unfold sail_misa_c_enabled.
        change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
        rewrite Hmisa.
        rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hb).
        apply bv_eq. vm_compute. reflexivity. }
      destruct (scalar_exact_board_bare_residue_two_fetch_callback sys h
          Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hrange0 Hrange1 Hpmp0 Hpmp1
          sampled Hrel Hcache Hcontrols HC)
        as (Hsource & Hbus & _ & fetched & ftrace & Hfetch & _ & Hfetchcache & Hframe).
      change (fetch_instr_direct (board_to_platform_cfg reset_adapter_board 0) h
        (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
      rewrite Hdecode in Hsource.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, ftrace. exact (conj Hfetch (conj Hfetchcache Hframe)). }
  assert (Hsafe : Forall scalar_ram_load_store_success
      (fetch32_txns (sys_ram sys) (hart_pc h))).
  { unfold fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_bare_base_alu_forward_round
      initial_ram disk sectors sys h s n op rd raw (hart_tlb h) ic
      Hinv (conj Hwait (conj Hpriv (conj Hmie Hlegal))) Hraw
      Hfetch_callback Hsafe)
    as (final & trace & Hsource & Hrun & Hobserved & Hclock & Hinv'
      & Hpc & Hpmp' & Hready' & Hcontrols).
  set (h' := set_sbuf (retire_base_alu h op rd (hart_tlb h) ic 4) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hram' : sys_ram sys' = sys_ram sys) by reflexivity.
  assert (Hmem' : reset_adapter_memory sys' = reset_adapter_memory sys) by reflexivity.
  exists sys', final, trace,
    (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))).
  split; [change (hart_pc h' = bv_add_Z (hart_pc h) 4); exact Hpc|].
  split; [change (csr_pmp (hart_csr h') = csr_pmp (hart_csr h)); exact Hpmp'|].
  split; [change (reset_branch_compute_ready h'); exact Hready'|].
  split; [exact Hram'|]. split; [exact Hmem'|]. split.
  - constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects reset_adapter_board)
      n false (fun _ => true) s (reset_adapter_memory sys) false final
      (reset_adapter_memory sys') trace).
    rewrite Hmem'. exact Hrun.
Qed.
