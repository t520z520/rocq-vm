(** Focused aligned Bare conditional-branch round.  The caller provides the
    concrete instruction word and the source readiness facts; this module
    supplies the exact source/Sail pairing and preserves the invariant. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBranch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBranch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRegisterSuccessorFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks.
From RocqVMProofs.SailEquiv Require Import UpperBranchComposition DecodeEquiv_Branch.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare Sv39EquivPmpScan FenceEquiv.
Import ListNotations.
Open Scope Z_scope.

Local Definition bare_branch_board := sail_rva20s64_board_config 0x80000000.
Local Definition bare_branch_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bare_branch_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs bare_branch_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition scalar_bare_branch_next_hart (h : HartState) (ram : RamState)
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) : HartState :=
  set_sbuf (retire_to
    (set_icache (set_tlb h (hart_tlb h))
      (icache_insert_half
        (icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half ram (hart_pc h)))
        (bv_add_Z (hart_pc h) 2)
        (ram_half ram (bv_add_Z (hart_pc h) 2))))
      (if branch_taken h op rs1 rs2
        then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
        else bv_add_Z (hart_pc h) 4)) [].

Definition scalar_bare_branch_source_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Definition scalar_bare_branch_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) : Prop :=
  Z.rem (bv_unsigned pc) 4 = 0 /\
  ram_word32 ram pc = encode_branch op imm12 rs1 rs2 /\
  range_contains (vb_ram_base bare_branch_board) (vb_ram_size bare_branch_board) pc W4 = true /\
  pmp_check pmp PrivM pc W4 AccFetch = true.

Theorem scalar_exact_board_bare_branch_matched_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (op : ST.bop)
    (imm12 : bv 12) (rs1 rs2 : reg_id) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_branch_source_ready h ->
  scalar_bare_branch_head (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h)
    op imm12 rs1 rs2 ->
  exists h' sys' final trace,
    hart_pc h' = (if branch_taken h op rs1 rs2
      then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
      else bv_add_Z (hart_pc h) 4) /\
    csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
    scalar_bare_branch_source_ready h' /\
    sys_ram sys' = sys_ram sys /\
    bare_branch_memory sys' = bare_branch_memory sys /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (bare_branch_input sys step_no) sys h s false sys' h' final trace
      (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))) /\
    sail_macro_step (sail_scalar_physical_effects bare_branch_board) step_no
      false (fun _ => true) s (bare_branch_memory sys) false final
      (bare_branch_memory sys') trace /\
    h' = scalar_bare_branch_next_hart h (sys_ram sys) op imm12 rs1 rs2.
Proof.
  intros (Hreach & Hcoherent & Hboundary) Hready Hhead.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  destruct Hhead as (Halign & Hword & Hrange & Hpmp).
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  assert (Hraw : raw = encode_branch op imm12 rs1 rs2) by exact Hword.
  assert (Hlow : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply encode_branch_low_two. }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs bare_branch_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hcallback : forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      fetch_instr_direct (board_to_platform_cfg bare_branch_board 0) h
        (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (decode32 raw) (hart_tlb h)
          (icache_insert_half
            (icache_insert_half (hart_icache h) (hart_pc h)
              (ram_half (sys_ram sys) (hart_pc h)))
            (bv_add_Z (hart_pc h) 2)
            (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2)))) /\
      bus_txns_step (ram_bus_step (vb_ram_base bare_branch_board)
        (vb_ram_size bare_branch_board))
        (fetch32_txns (sys_ram sys) (hart_pc h)) (sys_ram sys) (sys_ram sys) /\
      icache_byte_matches_ram (sys_ram sys)
        (icache_insert_half
          (icache_insert_half (hart_icache h) (hart_pc h)
            (ram_half (sys_ram sys) (hart_pc h)))
          (bv_add_Z (hart_pc h) 2)
          (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))) /\
      exists fetched ftrace,
        sail_run (sail_scalar_physical_effects bare_branch_board) (Sail.fetch tt)
          (sampled, bare_branch_memory sys) (ST.F_Base raw)
          (fetched, bare_branch_memory sys) ftrace /\
        R_scalar_direct_translation_cache (hart_tlb h) fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols.
    destruct (scalar_exact_board_bare_aligned_fetch_callback sys h Hcoherent
      Hpriv Hbare Hlegal Halign Hrange Hpmp Hlow sampled Hrel Hcache Hcontrols)
      as (Hsource & Hbus & Hcache' & fetched & ftrace & Hfetch & _ & Hfetch_cache & Hframe).
    split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hcache'|].
    exists fetched, ftrace. exact (conj Hfetch (conj Hfetch_cache Hframe)). }
  assert (Hsafe : Forall scalar_ram_load_store_success
      (fetch32_txns (sys_ram sys) (hart_pc h))).
  { unfold fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false
      Hboundary) as (_ & _ & _ & Hsample_rel & Hsample_cache & Hsample_controls & _ & _).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  specialize (Hcallback sampled Hsample_rel Hsample_cache Hsample_controls).
  destruct Hcallback as (Hfetch_source & Hfetch_bus & Hicache & fetched & ftrace
    & Hfetch_run & Hfetch_direct_cache & Hfetch_frame).
  rewrite Hraw in Hfetch_run.
  assert (Hfetch_input : fetch_instr_direct (board_to_platform_cfg bare_branch_board 0)
      h (fetch32_txns (sys_ram sys) (hart_pc h))
      (FetchOk 4 (encode_branch op imm12 rs1 rs2)
        (decode32 (encode_branch op imm12 rs1 rs2)) (hart_tlb h)
        (icache_insert_half
          (icache_insert_half (hart_icache h) (hart_pc h)
            (ram_half (sys_ram sys) (hart_pc h)))
          (bv_add_Z (hart_pc h) 2)
          (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))))).
  { rewrite <- Hraw. exact Hfetch_source. }
  destruct (scalar_exact_board_branch_from_matched_fetch_with_controls
      0x80000000 sys h s step_no op imm12 rs1 rs2 (hart_tlb h)
      (icache_insert_half
        (icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half (sys_ram sys) (hart_pc h)))
        (bv_add_Z (hart_pc h) 2)
        (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2)))
      (fetch32_txns (sys_ram sys) (hart_pc h)) Hboundary Hwait Hnone
      Hfetch_input Hfetch_bus
      (ex_intro _ fetched (ex_intro _ ftrace
        (conj Hfetch_run (conj Hfetch_direct_cache Hfetch_frame)))) Hsafe)
    as (final & trace & Hsource & Hmacro & Hobserved & Hclock & Hboundary' & Hcontrols).
  cbn zeta in Hsource, Hclock, Hboundary'.
  assert (Hredirect :
      (match (if branch_taken h op rs1 rs2
              then Some (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0)))
              else None) with
       | Some target => target
       | None => bv_add_Z (hart_pc h) 4
       end) =
      (if branch_taken h op rs1 rs2
       then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
       else bv_add_Z (hart_pc h) 4)).
  { destruct (branch_taken h op rs1 rs2); reflexivity. }
  rewrite Hredirect in Hsource, Hclock, Hboundary'.
  set (next_pc := if branch_taken h op rs1 rs2
    then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
    else bv_add_Z (hart_pc h) 4).
  set (h' := set_sbuf (retire_to
    (set_icache (set_tlb h (hart_tlb h))
      (icache_insert_half
        (icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half (sys_ram sys) (hart_pc h)))
        (bv_add_Z (hart_pc h) 2)
        (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2)))) next_pc) []).
  set (sys' := scalar_source_board_tick
    (scalar_source_board h' sys (sys_ram sys))).
  assert (Hreach' : clos_refl_trans SysState
      (fun before after => exists event, sys_step bare_branch_board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule). }
  assert (Hboundary_inv : scalar_exact_board_fetch_fault_invariant
      initial_ram disk sectors sys' h' final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split; [exact Hreach'|]. split.
    - change (ICacheBoundary.icache_byte_matches_ram (sys_ram sys)
        (hart_icache h')).
      unfold h'. cbn [set_sbuf retire_to set_pc set_csr set_tlb set_icache].
      exact Hicache.
    - exact Hboundary'. }
  assert (Hcsr' : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_to, set_sbuf, set_pc, set_csr. reflexivity. }
  assert (Hpmp' : csr_pmp (hart_csr h') = csr_pmp (hart_csr h)).
  { rewrite Hcsr'. reflexivity. }
  assert (Hready' : scalar_bare_branch_source_ready h').
  { unfold scalar_bare_branch_source_ready.
    assert (Hwait' : hart_wait h' = hart_wait h).
    { unfold h', set_sbuf, retire_to, set_pc, set_csr. reflexivity. }
    assert (Hpriv' : hart_priv h' = hart_priv h).
    { unfold h', set_sbuf, retire_to, set_pc, set_csr. reflexivity. }
    assert (Hmie' : csr_mie (hart_csr h') = csr_mie (hart_csr h)).
    { rewrite Hcsr'. cbn [bump_counters bump_counters_with set_counters]. reflexivity. }
    rewrite Hwait', Hpriv', Hmie'. exact (conj Hwait (conj Hpriv (conj Hmie Hlegal))). }
  assert (Hpc' : hart_pc h' = next_pc).
  { unfold h', next_pc, set_sbuf, retire_to, set_pc, set_csr. reflexivity. }
  assert (Hnext_hart : h' = scalar_bare_branch_next_hart h (sys_ram sys) op imm12 rs1 rs2).
  { unfold h', scalar_bare_branch_next_hart, next_pc. reflexivity. }
  assert (Hram' : sys_ram sys' = sys_ram sys) by reflexivity.
  assert (Hmemory' : bare_branch_memory sys' = bare_branch_memory sys) by reflexivity.
  exists h', sys', final, trace.
  split.
  - rewrite Hpc'. unfold next_pc. reflexivity.
  - split; [exact Hpmp'|]. split; [exact Hready'|].
    split; [exact Hram'|]. split; [exact Hmemory'|]. split.
    + constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hboundary_inv|exact Hcontrols].
    + split.
      * change (sail_macro_step (sail_scalar_physical_effects bare_branch_board)
        step_no false (fun _ => true) s (bare_branch_memory sys)
        false final (bare_branch_memory sys') trace).
        rewrite Hmemory'. exact Hmacro.
      * exact Hnext_hart.
Qed.
