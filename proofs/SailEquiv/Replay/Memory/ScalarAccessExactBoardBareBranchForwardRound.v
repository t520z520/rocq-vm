(** Shared matched-fetch branch round. The callback deliberately abstracts
    over fetch geometry: aligned words use the one-address callback; words at
    residue two use the split two-W2 callback. The branch/retirement proof is
    shared by both cases. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  ClockBridge HartStateEquiv IrqEquivTimerProfile BoundaryOutcomeAgreement
  SeqMacroOutcome MacroSchedule ICacheBoundary JumpAlignment ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaBranch ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardBranch
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessBoardControls
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache BareFetch RamChunks UpperBranchComposition
  DecodeEquiv_Branch IrqEquivUpdateFull SailIrqUpdate
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardInitialBare
  Sv39EquivPmpScan FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition branch_round_board := sail_rva20s64_board_config 0x80000000.
Local Definition branch_round_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_bare_branch_source_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Definition scalar_bare_branch_next_hart (h : HartState) (ram : RamState)
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) (tlb : TlbState)
    (ic : ICacheState) : HartState :=
  set_sbuf (retire_to (set_icache (set_tlb h tlb) ic)
    (if branch_taken h op rs1 rs2
      then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
      else bv_add_Z (hart_pc h) 4)) [].

(** Geometry-neutral contract shared by the aligned and split fetch adapters. *)
Definition scalar_bare_branch_matched_fetch_callback
    sys h s raw (tlb : TlbState) (ic : ICacheState)
    (txns : list BusTxn) : Prop :=
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct (board_to_platform_cfg branch_round_board 0) h txns
      (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base branch_round_board)
      (vb_ram_size branch_round_board)) txns (sys_ram sys) (sys_ram sys) /\
    icache_byte_matches_ram (sys_ram sys) ic /\
    exists fetched ftrace,
      sail_run (sail_scalar_physical_effects branch_round_board) (Sail.fetch tt)
        (sampled, branch_round_memory sys) (ST.F_Base raw)
        (fetched, branch_round_memory sys) ftrace /\
      R_hart (set_tlb h tlb) fetched /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled).

Theorem scalar_exact_board_bare_branch_forward_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (op : ST.bop)
    (imm12 : bv 12) (rs1 rs2 : reg_id) raw (tlb : TlbState)
    (ic : ICacheState) (txns : list BusTxn) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_branch_source_ready h ->
  raw = ram_word32 (sys_ram sys) (hart_pc h) ->
  raw = encode_branch op imm12 rs1 rs2 ->
  scalar_bare_branch_matched_fetch_callback sys h s raw tlb ic txns ->
  Forall scalar_ram_load_store_success txns ->
  exists h' sys' final trace,
    hart_pc h' = (if branch_taken h op rs1 rs2
      then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
      else bv_add_Z (hart_pc h) 4) /\
    csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
    scalar_bare_branch_source_ready h' /\
    sys_ram sys' = sys_ram sys /\
    branch_round_memory sys' = branch_round_memory sys /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      {| input_irqs := derive_irqs branch_round_board sys 0;
         input_mtime := clint_mtime (sys_clint sys); input_step_no := step_no;
         input_exit_wait := false; input_tick := fun _ => true |}
      sys h s false sys' h' final trace
      (mkHartMacroObservation HRetired txns) /\
    sail_macro_step (sail_scalar_physical_effects branch_round_board) step_no
      false (fun _ => true) s (branch_round_memory sys) false final
      (branch_round_memory sys') trace /\
    h' = scalar_bare_branch_next_hart h (sys_ram sys) op imm12 rs1 rs2 tlb ic.
Proof.
  intros Hinvariant Hready Hraw Hword Hcallback Hsafe.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs branch_round_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false
    Hboundary) as (_ & _ & _ & Hsample_rel & Hsample_cache & Hsample_controls & _ & Hmisa).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  specialize (Hcallback sampled Hsample_rel Hsample_cache Hsample_controls).
  assert (Hmisa_same : ST.register_lookup sail_r_misa sampled =
      ST.register_lookup sail_r_misa s).
  { etransitivity; [exact Hmisa|]. symmetry.
    exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
  specialize (Hcallback Hmisa_same).
  destruct Hcallback as (Hfetch_source & Hfetch_bus & Hicache & fetched & ftrace
    & Hfetch_run & Hfetch_hart & Hfetch_cache & Hfetch_frame).
  rewrite Hword in Hfetch_run.
  assert (Hfetch_input : fetch_instr_direct (board_to_platform_cfg branch_round_board 0)
      h txns (FetchOk 4 (encode_branch op imm12 rs1 rs2)
        (decode32 (encode_branch op imm12 rs1 rs2)) tlb ic)).
  { rewrite <- Hword. exact Hfetch_source. }
  assert (Hbus : bus_txns_step (ram_bus_step (vb_ram_base branch_round_board)
      (vb_ram_size branch_round_board)) txns (sys_ram sys) (sys_ram sys)) by exact Hfetch_bus.
  assert (Hsafe_fetch : Forall scalar_ram_load_store_success txns) by exact Hsafe.
  destruct (scalar_exact_board_branch_from_matched_fetch_with_controls
      0x80000000 sys h s step_no op imm12 rs1 rs2 tlb ic txns
      Hboundary Hwait Hnone Hfetch_input Hbus
      (ex_intro _ fetched (ex_intro _ ftrace
        (conj Hfetch_run (conj Hfetch_cache Hfetch_frame)))) Hsafe_fetch)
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
  set (h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) ic) next_pc) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hreach' : clos_refl_trans SysState
      (fun before after => exists event, sys_step branch_round_board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule). }
  assert (Hboundary_inv : scalar_exact_board_fetch_fault_invariant
      initial_ram disk sectors sys' h' final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split; [exact Hreach'|]. split.
    - change (ICacheBoundary.icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h'. cbn [set_sbuf retire_to set_pc set_csr set_tlb set_icache]. exact Hicache.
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
  assert (Hnext_hart : h' = scalar_bare_branch_next_hart h (sys_ram sys)
      op imm12 rs1 rs2 tlb ic).
  { unfold h', scalar_bare_branch_next_hart, next_pc. reflexivity. }
  assert (Hram' : sys_ram sys' = sys_ram sys) by reflexivity.
  assert (Hmemory' : branch_round_memory sys' = branch_round_memory sys) by reflexivity.
  exists h', sys', final, trace.
  split; [rewrite Hpc'; unfold next_pc; reflexivity|].
  split; [exact Hpmp'|]. split; [exact Hready'|].
  split; [exact Hram'|]. split; [exact Hmemory'|]. split.
  - constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hboundary_inv|exact Hcontrols].
  - split.
    + change (sail_macro_step (sail_scalar_physical_effects branch_round_board)
        step_no false (fun _ => true) s (branch_round_memory sys)
        false final (branch_round_memory sys') trace).
      rewrite Hmemory'. exact Hmacro.
    + exact Hnext_hart.
Qed.
