(** * Identify a noncompressed active trap from its fetched instruction bits *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge PCBridge ActiveOpImm MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ScalarAccessEarlyReturnInversion.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_invert_active_prefix Hrun Hno_extra Hexpected :=
  let middle := fresh "middle" in
  let value := fresh "value" in
  let prefix := fresh "prefix" in
  let suffix := fresh "suffix" in
  let Hactual := fresh "Hactual_prefix" in
  let Hrest := fresh "Hrest" in
  let Htrace := fresh "Hconcat" in
  let Hvalue := fresh "Hvalue" in
  let Hmiddle := fresh "Hmiddle" in
  first [
    destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace)
  | destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace) ];
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
    as (Hvalue & Hmiddle & _);
  subst value middle;
  clear Hrun Htrace Hactual;
  rename Hrest into Hrun;
  cbn beta iota zeta in Hrun.

Local Ltac scalar_invert_active_reg Hrun Hno_extra :=
  lazymatch type of Hrun with
  | sail_run ?handle
      (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR (ST.Defs.read_reg ?r)) _))
      (?regs, ?mem) _ _ _ =>
      let Hcanonical := fresh "Hcanonical" in
      assert (Hcanonical : exists tr, sail_run handle (ST.Defs.read_reg r)
        (regs, mem) (ST.register_lookup r regs) (regs, mem) tr)
        by (eexists; econstructor; [reflexivity|constructor]);
      let tr := fresh "tregister" in
      destruct Hcanonical as [tr Hcanonical];
      scalar_invert_active_prefix Hrun Hno_extra Hcanonical;
      clear Hcanonical
  end.

Local Ltac scalar_peel_active_lift Hrun Hno_extra result :=
  let middle := fresh "middle" in
  let prefix := fresh "prefix" in
  let suffix := fresh "suffix" in
  let Hactual := fresh "Hprefix" in
  let Hrest := fresh "Hrest" in
  first [
    destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _)
  | destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _)
  | destruct (scalar_run_lift_then_catch3_inversion _ Hno_extra _ _ _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _) ];
  clear Hrun Hactual;
  rename Hrest into Hrun;
  cbn beta iota zeta in Hrun.

Local Ltac scalar_peel_active_unit Hrun Hno_extra :=
  let result := fresh "unused" in scalar_peel_active_lift Hrun Hno_extra result.

Local Ltac scalar_finish_active_return Hrun :=
  cbn [ST.Defs.bind ST.Defs.catch_early_return ST.Interface.iMon_bind] in Hrun;
  dependent destruction Hrun.

Local Ltac scalar_peel_active_execution Hrun Hno_extra :=
  let execution := fresh "execution" in
  scalar_peel_active_lift Hrun Hno_extra execution;
  destruct execution; cbn beta iota zeta in Hrun;
    first [rewrite mr_bind_return in Hrun
      | rewrite mr_bind_returnm in Hrun
      | scalar_peel_active_unit Hrun Hno_extra;
        first [rewrite mr_bind_return in Hrun | rewrite mr_bind_returnm in Hrun]];
    cbn beta iota zeta in Hrun.

Local Ltac scalar_finish_base_fetch Hrun word :=
  scalar_finish_active_return Hrun;
  first [exact I |
    left; exists word;
    split; [reflexivity|]; split; [reflexivity|];
    change (bv_zero_extend 32 word = word);
    now rewrite bv_zero_extend_idemp].

Local Ltac scalar_finish_compressed_fetch Hrun half :=
  scalar_finish_active_return Hrun;
  first [exact I |
    right; exists half; repeat split; reflexivity].

Theorem sail_scalar_run_hart_active_fetch_form bcfg step_no
    s mem fetched fetched_mem fetch_result t_dispatch t_fetch active_final t_active step :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.fetch tt) (s, mem) fetch_result (fetched, fetched_mem) t_fetch ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) step active_final t_active ->
  match step with
  | ST.Step_Fetch_Failure ctx => fetch_result = ST.F_Error ctx
  | ST.Step_Execute (_, info) =>
      (exists word, fetch_result = ST.F_Base word /\ ST.instr_info_compressed info = false /\
        ST.instr_info_instbits info = word) \/
      (exists half, fetch_result = ST.F_RVC half /\ ST.instr_info_compressed info = true /\
        ST.instr_info_instbits info = bv_zero_extend 32 half)
  | ST.Step_Ext_Fetch_Failure fault => fetch_result = ST.F_Ext_Error fault
  | _ => False
  end.
Proof.
  intros handle Hirq Hfetch Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) false (s, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hvirtual : forall regs memory, exists tr, sail_run handle (Sail.inVirtualPrivilege tt)
    (regs, memory) (Sail.privLevel_is_virtual (ST.register_lookup sail_priv_reg regs))
    (regs, memory) tr).
  { intros regs memory. unfold Sail.inVirtualPrivilege, sail_priv_reg.
    eexists. econstructor; [reflexivity|constructor]. }
  unfold Sail.run_hart_active in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hirq.
  try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  destruct (Hvirtual s mem) as [tvirtual Hvirtual_before].
  scalar_invert_active_prefix Hrun Hno_extra Hvirtual_before.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hreenter.
  scalar_invert_active_prefix Hrun Hno_extra Hfetch.
  destruct fetch_result as [ext_error | word | half | fetch_context];
    cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback] in Hrun.
  all: try solve [scalar_finish_active_return Hrun; constructor].
  all: scalar_invert_active_reg Hrun Hno_extra;
       scalar_invert_active_reg Hrun Hno_extra;
       scalar_invert_active_reg Hrun Hno_extra;
       destruct (Hvirtual fetched fetched_mem) as (tvirtual_fetch & Hvirtual_after);
       scalar_invert_active_prefix Hrun Hno_extra Hvirtual_after;
       rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun;
       cbn beta iota zeta in Hrun; try rewrite mr_seq_return in Hrun;
       scalar_peel_active_lift Hrun Hno_extra instruction;
       cbn [Sail.get_config_print_instr] in Hrun; repeat rewrite mr_seq_return in Hrun.
  - unfold ST.Defs.and_boolM in Hrun.
    scalar_peel_active_lift Hrun Hno_extra landing.
    destruct landing; cbn beta iota zeta in Hrun;
      try rewrite mr_bind_returnm in Hrun; cbn beta iota zeta in Hrun.
    + destruct (Sail.is_lpad_instruction instruction); cbn beta iota zeta in Hrun.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_execution Hrun Hno_extra; scalar_finish_base_fetch Hrun word.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_finish_base_fetch Hrun word.
    + scalar_peel_active_unit Hrun Hno_extra.
      scalar_peel_active_unit Hrun Hno_extra.
      scalar_peel_active_execution Hrun Hno_extra; scalar_finish_base_fetch Hrun word.
  - scalar_peel_active_lift Hrun Hno_extra landing.
    destruct landing; cbn beta iota zeta in Hrun.
    + scalar_peel_active_unit Hrun Hno_extra.
      scalar_finish_compressed_fetch Hrun half.
    + scalar_peel_active_lift Hrun Hno_extra enabled.
      destruct enabled; cbn beta iota zeta in Hrun.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_execution Hrun Hno_extra; scalar_finish_compressed_fetch Hrun half.
      * scalar_finish_compressed_fetch Hrun half.
Qed.

Theorem sail_scalar_run_hart_active_fetch_bits bcfg step_no
    s mem fetched fetched_mem fetch_result t_dispatch t_fetch active_final t_active step :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.fetch tt) (s, mem) fetch_result (fetched, fetched_mem) t_fetch ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) step active_final t_active ->
  match step with
  | ST.Step_Fetch_Failure ctx => fetch_result = ST.F_Error ctx
  | ST.Step_Execute (_, info) =>
      (exists word, fetch_result = ST.F_Base word /\ ST.instr_info_compressed info = false /\
        ST.instr_info_instbits info = word) \/
      (exists half, fetch_result = ST.F_RVC half /\ ST.instr_info_compressed info = true /\
        ST.instr_info_instbits info = bv_zero_extend 32 half)
  | _ => True
  end.
Proof.
  intros handle Hirq Hfetch Hrun.
  pose proof (sail_scalar_run_hart_active_fetch_form bcfg step_no s mem fetched fetched_mem
    fetch_result t_dispatch t_fetch active_final t_active step Hirq Hfetch Hrun) as Hform.
  destruct step; try exact I; exact Hform.
Qed.

Theorem sail_scalar_run_hart_active_fetch_origin bcfg step_no
    s mem fetched fetched_mem fetch_result t_dispatch t_fetch active_final t_active step :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.fetch tt) (s, mem) fetch_result (fetched, fetched_mem) t_fetch ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) step active_final t_active ->
  match step with
  | ST.Step_Fetch_Failure ctx => fetch_result = ST.F_Error ctx
  | ST.Step_Execute (_, info) =>
      ST.instr_info_compressed info = false -> fetch_result = ST.F_Base (ST.instr_info_instbits info)
  | _ => True
  end.
Proof.
  intros handle Hirq Hfetch Hrun.
  pose proof (sail_scalar_run_hart_active_fetch_bits bcfg step_no s mem fetched fetched_mem
    fetch_result t_dispatch t_fetch active_final t_active step Hirq Hfetch Hrun) as Hbits.
  destruct step; try exact Hbits.
  destruct p as [execution info]. intros Hcompressed.
  destruct Hbits as [(word & Hbase & _ & Hword) | (half & _ & Hflag & _)].
  - now rewrite Hword.
  - congruence.
Qed.

Theorem sail_scalar_run_hart_active_noncompressed_trap_has_base_fetch bcfg step_no
    s mem fetched fetched_mem fetch_result t_dispatch t_fetch active_final t_active
    fault_priv context fault_pc info (raw : word32) :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.fetch tt) (s, mem) fetch_result (fetched, fetched_mem) t_fetch ->
  sail_run handle (Sail.run_hart_active step_no)
    (s, mem) (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)) active_final t_active ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  fetch_result = ST.F_Base raw.
Proof.
  intros handle Hirq Hfetch Hrun Hcompressed Hbits.
  pose proof (sail_scalar_run_hart_active_fetch_origin bcfg step_no s mem fetched fetched_mem
    fetch_result t_dispatch t_fetch active_final t_active
    (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)) Hirq Hfetch Hrun Hcompressed) as Horigin.
  now rewrite Hbits in Horigin.
Qed.

From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailMacroOutcome BoundaryOutcomeAgreement
  SeqMacroOutcome IrqEquivUpdateFull ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_exact_board_reachable_observed_base_trap_fetch_matches `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    fault_priv context fault_pc info (raw : word32) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  hart_wait h = false /\
  exists fetch_txns tlb ic fetched t_fetch,
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns.
Proof.
  intros board handle rom ram mem sampled initial Hinvariant Hactual Hobserve Htyped Hcompressed Hbits.
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace cause trap_address Hinvariant Hactual Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & fetch_txns & source &
      result & tlb & fetched & t_fetch & _ & _ & Hdispatch & Hactive & Hobservation & _ & Hsafe & Hmatch).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true) initial s mem
    waiting final final_mem trace waiting final final_mem trace Hactual Hactual
    _ _ Hobservation Htyped) as Hselected.
  assert (Hstep : observed = ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)).
  { exact (f_equal smo_raw_step Hselected). }
  rewrite Hstep in Hactive.
  pose proof Hmatch as (_ & _ & Hagree & Hfetch & _).
  pose proof (sail_scalar_run_hart_active_noncompressed_trap_has_base_fetch board step_no
    sampled mem fetched mem result t_dispatch t_fetch executed t_active fault_priv context
    fault_pc info raw Hdispatch Hfetch Hactive Hcompressed Hbits) as Hresult.
  subst result.
  inversion Hagree; subst.
  split; [exact Hwait|].
  exists fetch_txns, tlb, ic, fetched, t_fetch.
  exact (conj Hmatch Hsafe).
Qed.
