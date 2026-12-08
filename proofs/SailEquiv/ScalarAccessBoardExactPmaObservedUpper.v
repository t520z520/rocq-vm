(** * LUI and AUIPC retirement from the observed typed 32-bit instruction *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv IrqEquivTimerProfile ICacheBoundary
  DecodeEquiv_Upper ExecEquiv_Upper UpperBranchComposition ScalarAccessBoardDispatchUpper
  ScalarAccessBoardIntWrite ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaIntWrite ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_upper_retires_with_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info (op : ST.uop) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let imm := bv_extract 12 20 raw in
  let rd := bv_extract 7 5 raw in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = uop_opcode op ->
  exists fetch_txns tlb ic,
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (upper_result h imm op) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    ((exists result, fetch_instr_direct cfg h fetch_txns result) /\
      bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys)) /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (vm_upper op rd (upper_imm imm))) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial raw imm rd Hinvariant Hactual Hretired Htyped Hcompressed Hop.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw
    Hinvariant Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hactive & fetch_txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  pose proof (scalar_upper_raw_encoding raw op Hop) as Hraw.
  change (encode_upper op imm rd = raw) in Hraw.
  pose proof (vm_decode_upper op imm rd) as Hdecode.
  rewrite Hraw in Hdecode.
  set (sail_insn := ST.UTYPE (imm, ST.Regidx rd, op)).
  assert (Hsail : forall ps,
    ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
    exists t, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      ps sail_insn ps t).
  { intros ps _. rewrite <- Hraw, sail_decode_upper. exists []. constructor. }
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  rewrite Hdecode in Hsource.
  destruct (scalar_exact_board_int_write_from_fetch_with_controls
    0x80000000 sys h s step_no 4 raw (vm_upper op rd (upper_imm imm)) sail_insn (ST.F_Base raw)
    rd (upper_result h imm op) tlb ic fetch_txns Hboundary Hactive Hno_irq
    (fun _ _ _ _ =>
      conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ t_fetch (conj Hfetch (conj Hcache Hframe))))))
    (fun sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hgenerated Hexec =>
      scalar_sail_base_write_active board mem s sampled fetched result step_no raw sail_insn td tf te
        Hsail Hmisa Hlanding Hdispatch Hgenerated Hexec)
    (fun body Hr => execute_upper_exact reject_effects
      (set_icache (set_tlb h tlb) ic) body imm rd op (R_hart_pc _ _ Hr) (R_hart_xregs _ _ Hr)))
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  - intro Hf. destruct op.
    + exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h fetch_txns 4 raw tlb ic rd
        (upper_imm imm) false Hactive Hno_irq Hf).
    + exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h fetch_txns 4 raw tlb ic rd
        (upper_imm imm) true Hactive Hno_irq Hf).
  - exact Hsafe.
  - destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
      as (Hwaiting & Hend & Hmemory & _).
    subst paired.
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
      fetch_txns 4 raw (Some (vm_upper op rd (upper_imm imm))) tlb ic ram
      Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
    exists fetch_txns, tlb, ic.
    split.
    { split; [eexists; exact Hsource|exact Hbus]. }
    refine (conj Hsource (conj Hlabel (conj Hclocked (conj _ (conj Hwaiting
      (conj Hmemory Hcontrols)))))).
    split.
    + eapply rt_trans; [exact Hreach|].
      destruct Hclocked as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    + split; [|exact Hexact].
      change (icache_byte_matches_ram ram
        (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd (upper_result h imm op)))).
      unfold write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch.
Qed.

Theorem scalar_exact_board_reachable_observed_upper_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info (op : ST.uop) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let imm := bv_extract 12 20 raw in
  let rd := bv_extract 7 5 raw in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = uop_opcode op ->
  exists fetch_txns tlb ic,
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (upper_result h imm op) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (vm_upper op rd (upper_imm imm))) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial raw imm rd
    Hinvariant Hactual Hretired Htyped Hcompressed Hop.
  destruct (scalar_exact_board_reachable_observed_upper_retires_with_fetch
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info op
    Hinvariant Hactual Hretired Htyped Hcompressed Hop)
    as (fetch_txns & tlb & ic & _ & Hround).
  exists fetch_txns, tlb, ic. exact Hround.
Qed.
