(** Residue-two branch adapter.  The shared retirement round is imported from
    the callback-based branch core; only the split W2 fetch geometry is local. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  MacroSchedule SeqMacroOutcome ICacheBoundary IrqEquivTimerProfile
  UpperBranchComposition DecodeEquiv_Branch JumpAlignment
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBranch
  ScalarAccessBoardControls ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessDirectTranslationCache BareFetch RamChunks
  ScalarAccessBoardInitialBare Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessExactBoardBareResidueTwoFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBranchForwardRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition residue_branch_board := sail_rva20s64_board_config 0x80000000.
Local Definition residue_branch_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition residue_branch_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs residue_branch_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition scalar_bare_branch_residue_two_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) : Prop :=
  Z.rem (bv_unsigned pc) 4 = 2 /\
  ram_word32 ram pc = encode_branch op imm12 rs1 rs2 /\
  is_compressed (ram_half ram pc) = false /\
  range_contains (vb_ram_base residue_branch_board)
    (vb_ram_size residue_branch_board) pc W2 = true /\
  range_contains (vb_ram_base residue_branch_board)
    (vb_ram_size residue_branch_board) (bv_add_Z pc 2) W2 = true /\
  pmp_check pmp PrivM pc W2 AccFetch = true /\
  pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true.

Theorem scalar_exact_board_bare_residue_two_branch_matched_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (op : ST.bop)
    (imm12 : bv 12) (rs1 rs2 : reg_id) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_branch_source_ready h ->
  scalar_bare_branch_residue_two_head (sys_ram sys) (csr_pmp (hart_csr h))
    (hart_pc h) op imm12 rs1 rs2 ->
  exists h' sys' final trace,
    hart_pc h' = (if branch_taken h op rs1 rs2
      then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
      else bv_add_Z (hart_pc h) 4) /\
    csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
    scalar_bare_branch_source_ready h' /\
    sys_ram sys' = sys_ram sys /\
    residue_branch_memory sys' = residue_branch_memory sys /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (residue_branch_input sys step_no) sys h s false sys' h' final trace
      (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))) /\
    sail_macro_step (sail_scalar_physical_effects residue_branch_board) step_no
      false (fun _ => true) s (residue_branch_memory sys) false final
      (residue_branch_memory sys') trace /\
    h' = scalar_bare_branch_next_hart h (sys_ram sys) op imm12 rs1 rs2
      (hart_tlb h)
      (icache_insert_half
        (icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half (sys_ram sys) (hart_pc h)))
        (bv_add_Z (hart_pc h) 2)
        (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
Proof.
  intros (Hreach & Hcoherent & Hboundary) Hready Hhead.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  destruct Hhead as (Hrem & Hword & Hbase & Hrange_low & Hrange_high & Hpmp_low & Hpmp_high).
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  assert (Hraw : raw = encode_branch op imm12 rs1 rs2) by exact Hword.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hcoherent0 : icache_byte_matches_ram (sys_ram sys) (hart_icache h)) by exact Hcoherent.
  set (ic1 := icache_insert_half (hart_icache h) (hart_pc h)
    (ram_half (sys_ram sys) (hart_pc h))).
  set (ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
    (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  assert (Hfetch_callback : scalar_bare_branch_matched_fetch_callback
      sys h s raw (hart_tlb h) ic (fetch32_txns (sys_ram sys) (hart_pc h))).
  { intros sampled Hrel Hcache Hcontrols Hmisa.
    assert (HC : sail_misa_c_enabled sampled).
    { unfold sail_misa_c_enabled.
      change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
      rewrite Hmisa.
      rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
      apply bv_eq. vm_compute. reflexivity. }
    destruct (scalar_exact_board_bare_residue_two_fetch_callback sys h
      Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hrange_low Hrange_high
      Hpmp_low Hpmp_high sampled Hrel Hcache Hcontrols HC)
      as (Hsource & Hbus & Hicache & fetched & ftrace
        & Hfetch_run & Hfetch_hart & Hfetch_cache & Hframe).
    change (fetch_instr_direct (board_to_platform_cfg residue_branch_board 0) h
      (fetch32_txns (sys_ram sys) (hart_pc h))
      (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hicache|].
    exists fetched, ftrace. exact (conj Hfetch_run
      (conj Hfetch_hart (conj Hfetch_cache Hframe))). }
  assert (Hsafe : Forall scalar_ram_load_store_success
      (fetch32_txns (sys_ram sys) (hart_pc h))).
  { unfold fetch32_txns. constructor;
      [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_bare_branch_forward_round
      initial_ram disk sectors sys h s step_no op imm12 rs1 rs2 raw
      (hart_tlb h) ic (fetch32_txns (sys_ram sys) (hart_pc h))
      (conj Hreach (conj Hcoherent Hboundary))
      (conj Hwait (conj Hpriv (conj Hmie Hlegal)))
      eq_refl Hraw Hfetch_callback Hsafe)
    as (h' & sys' & final & trace & Hpc & Hpmp' & Hready' & Hram' & Hmemory'
      & Hround & Hmacro & Hnext).
  exists h', sys', final, trace.
  split; [exact Hpc|]. split; [exact Hpmp'|]. split; [exact Hready'|].
  split; [exact Hram'|]. split; [exact Hmemory'|]. split.
  - exact Hround.
  - split.
    + change (sail_macro_step (sail_scalar_physical_effects residue_branch_board)
        step_no false (fun _ => true) s (residue_branch_memory sys)
        false final (residue_branch_memory sys') trace).
      exact Hmacro.
    + exact Hnext.
Qed.
