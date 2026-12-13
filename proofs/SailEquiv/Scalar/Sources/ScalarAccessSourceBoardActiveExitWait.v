(** * Changing the WFI-exit input of a source-labelled board round *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessSourceActiveExitWait HartStateEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Section SourceBoardActiveExit.
Context `{FloatOps}.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_exact_board_source_labelled_round_with_exit
    exit_wait sys h observation sys' h' : Prop :=
  let irqs := with_wfi_exit (derive_irqs board sys 0) exit_wait in
  (hart_labeled_macro_step translate_addr_direct cfg irqs
     (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
     h (sys_ram sys) observation h' (sys_ram sys') \/
   exists after_bus,
     hart_labeled_macro_step translate_addr_direct cfg irqs
       (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
       h sys observation h' after_bus) /\
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys'.

Local Lemma scalar_board_clear_exit_irqs sys :
  with_wfi_exit (derive_irqs board sys 0) false = derive_irqs board sys 0.
Proof. reflexivity. Qed.

Theorem scalar_exact_board_source_labelled_round_with_exit_agrees
    exit_wait sys h s observation sys' h' :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (exit_wait = false \/
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) ->
  (scalar_exact_board_source_labelled_round sys h observation sys' h' <->
   scalar_exact_board_source_labelled_round_with_exit exit_wait sys h observation sys' h').
Proof.
  intros Hrelated Hexit.
  unfold scalar_exact_board_source_labelled_round_with_exit.
  cbv zeta.
  destruct Hexit as [-> | Hactive].
  - now rewrite scalar_board_clear_exit_irqs.
  - assert (Hwait : hart_wait h = false).
    { destruct (hart_wait h) eqn:Hwait; [|reflexivity].
      destruct (R_hart_wait_true _ _ (scalar_exact_boundary_hart _ _ _ _ Hrelated) Hwait)
        as (reason & info & Hwaiting).
      change (sail_hart_state s = ST.HART_ACTIVE tt) in Hactive.
      rewrite Hactive in Hwaiting. discriminate. }
    assert (Hchanges : forall a b,
      scalar_exact_board_source_labelled_round_with_exit a sys h observation sys' h' ->
      scalar_exact_board_source_labelled_round_with_exit b sys h observation sys' h').
    { intros a b [Hround Hsilent]. split; [|exact Hsilent].
      destruct Hround as [Hram | (after_bus & Hbus)].
      - left. eapply hart_labeled_macro_active_wfi_exit; eassumption.
      - right. exists after_bus. eapply hart_labeled_macro_active_wfi_exit; eassumption. }
    assert (Hdefault : scalar_exact_board_source_labelled_round sys h observation sys' h' =
      scalar_exact_board_source_labelled_round_with_exit false sys h observation sys' h').
    { unfold scalar_exact_board_source_labelled_round_with_exit. cbv zeta.
      now rewrite scalar_board_clear_exit_irqs. }
    rewrite Hdefault. change
      (scalar_exact_board_source_labelled_round_with_exit false sys h observation sys' h' <->
       scalar_exact_board_source_labelled_round_with_exit exit_wait sys h observation sys' h').
    split; apply Hchanges.
Qed.
End SourceBoardActiveExit.
