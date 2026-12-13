(** * Exact-PMA replay for certified Zbb and Zbs operations *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull EcallEbreakEquiv_CDecode MacroSchedule XRegBridge
  ScalarAccessBoardBitmanip ScalarAccessBoardExactPmaBaseWriteReplay
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude BExtEquiv_Zbs.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_bitmanip_decoder_read (event : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match event with
  | SI.IEvent (SI.RegRead r _) _ => r = sail_r_misa
  | _ => False
  end.

(** The certificate ties the two decoders to the same instruction word.
    Its decoder trace reads at most MISA, so it can be replayed after fetch. *)
Definition scalar_exact_board_bitmanip_decoded s raw rd source_insn sail_insn eval : Prop :=
  (exists rs1, R_scalar_bitmanip rs1 rd source_insn sail_insn eval) /\
  decode32 raw = Some source_insn /\
  exists decoder trace,
    ST.register_lookup sail_r_misa decoder = ST.register_lookup sail_r_misa s /\
    sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      decoder sail_insn decoder trace /\
    Forall scalar_bitmanip_decoder_read trace.

Definition scalar_exact_board_bitmanip_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw rd source_insn sail_insn eval fetched trace,
    scalar_exact_board_bitmanip_decoded s raw rd source_insn sail_insn eval /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_bitmanip_round i sys h s :
  related sys h s ->
  scalar_exact_board_bitmanip_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & rd & ins & sail_insn & eval & fetched & tf & Hdecoded & Hfetch).
  pose proof Hrelated as (_ & _ & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct Hdecoded as ((rs1 & Hkind) & Hdecode & decoder & td & Hmisa & Hrun & Hreads).
  apply (scalar_exact_board_base_write_round initial_ram disk sectors i sys h s
    raw fetched tf ins sail_insn rd (eval h) Hrelated Hwait Hnone Hfetch Hdecode).
  - intros addressed Hsame. exists td.
    eapply replay_register_reads; [exact Hrun|].
    eapply Forall_impl; [|exact Hreads].
    intros [T event answer] Hevent.
    destruct event; cbn [scalar_bitmanip_decoder_read read_event_agrees] in *; try contradiction.
    now rewrite Hevent, Hmisa, Hsame.
  - intros body tlb ic Hbody.
    exact (sail_scalar_execute_bitmanip reject_effects h body rs1 rd ins sail_insn eval
      Hkind (R_hart_xregs _ _ Hbody)).
  - intros txns tlb ic Hsource. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hsource|].
    do 6 right. destruct Hkind.
    all: first [left; do 3 eexists; split; reflexivity
      | right; left; do 3 eexists; split; reflexivity
      | right; right; do 2 eexists; split; reflexivity].
Qed.

End Replay.

Local Definition bitmanip_fixture_state :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.

Local Definition bitmanip_fixture_run raw :=
  run_sail 32 (with_registers reject_effects) (Sail.ext_decode raw) bitmanip_fixture_state.

Local Definition bitmanip_fixture_trace raw :=
  match bitmanip_fixture_run raw with inl (_, _, trace) => trace | inr _ => [] end.

Local Lemma scalar_exact_bitmanip_from_fixture s raw rd ins sail_insn eval :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  (exists rs1, R_scalar_bitmanip rs1 rd ins sail_insn eval) ->
  decode32 raw = Some ins ->
  bitmanip_fixture_run raw = inl (sail_insn, bitmanip_fixture_state, bitmanip_fixture_trace raw) ->
  Forall scalar_bitmanip_decoder_read (bitmanip_fixture_trace raw) ->
  scalar_exact_board_bitmanip_decoded s raw rd ins sail_insn eval.
Proof.
  intros Hmisa Hkind Hsource Hrun Hreads.
  split; [exact Hkind|]. split; [exact Hsource|].
  exists bitmanip_fixture_state, (bitmanip_fixture_trace raw). split.
  - unfold bitmanip_fixture_state. now rewrite register_lookup_set_same, Hmisa.
  - split; [exact (run_sail_sound _ _ _ _ _ _ _ Hrun) | exact Hreads].
Qed.

Lemma scalar_exact_board_clz_x0_decoder s :
  let x0 := Z_to_bv 5 0 in
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  scalar_exact_board_bitmanip_decoded s (Z_to_bv 32 0x60001013) x0
    (I_BitmanipUn BmCLZ x0 x0) (ST.CLZ (ST.Regidx x0, ST.Regidx x0))
    (fun h => eval_bitmanip_un BmCLZ (read_xreg h x0)).
Proof.
  intros x0 Hmisa. apply scalar_exact_bitmanip_from_fixture; [exact Hmisa| | | |].
  - exists x0. apply ScalarZbbCLZ.
  - vm_compute. f_equal. f_equal; apply bv_eq; reflexivity.
  - vm_compute.
    repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
  - vm_compute. repeat constructor.
Qed.

Lemma scalar_exact_board_bset_x0_decoder s :
  let x0 := Z_to_bv 5 0 in
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  scalar_exact_board_bitmanip_decoded s (Z_to_bv 32 0x28001033) x0
    (I_Bitmanip BmBSET x0 x0 x0)
    (ST.ZBS_RTYPE (ST.Regidx x0, ST.Regidx x0, ST.Regidx x0, ST.BSET))
    (fun h => eval_bitmanip_bin BmBSET (read_xreg h x0) (read_xreg h x0)).
Proof.
  intros x0 Hmisa. apply scalar_exact_bitmanip_from_fixture; [exact Hmisa| | | |].
  - exists x0. apply ScalarZbsRegister.
    right; right; right; split; reflexivity.
  - vm_compute. f_equal. f_equal; apply bv_eq; reflexivity.
  - vm_compute.
    repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
  - vm_compute. repeat constructor.
Qed.
