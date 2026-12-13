(** * Configuration register frame of a successful RAM instruction *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv PCBridge ClockBridge
  TryStepSuccess XRegBridge ScalarAccessLoadState IrqEquivUpdateFull
  ScalarAccessBoardScalarSetup ScalarAccessBoardPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_control_registers : list ST.register :=
  [ST.R_list_PMA_Region ST.pma_regions;
   ST.R_option_bitvector_64 ST.htif_tohost_base;
   ST.R_bitvector_64 ST.mcyclecfg;
   ST.R_bitvector_64 ST.minstretcfg;
   ST.R_bitvector_64 ST.mseccfg;
   ST.R_bitvector_64 ST.menvcfg;
   ST.R_bitvector_64 ST.senvcfg].

Definition scalar_board_controls_preserved (s s' : ST.regstate) : Prop :=
  forall r, In r scalar_board_control_registers ->
    ST.register_lookup r s' = ST.register_lookup r s.

Lemma scalar_board_controls_through_translation s fetched translated :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  scalar_board_controls_preserved s translated.
Proof.
  intros Hfetch Htranslate r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction;
    apply (scalar_board_data_register_frame s fetched translated);
    try assumption; reflexivity || discriminate.
Qed.

Lemma scalar_board_controls_through_xwrite s rd value :
  scalar_board_controls_preserved s (sail_xwrite s rd value).
Proof.
  intros r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction;
    first [apply sail_xwrite_lookup_other_bucket; intros; discriminate |
           apply sail_xwrite_lookup_other_number; cbn [ST.num_of_register_bitvector_64]; lia].
Qed.

Lemma scalar_board_controls_through_clock s :
  scalar_board_controls_preserved s (tick_clock_state (successful_try_step_state s)).
Proof.
  intros r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction;
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity;
    reflexivity.
Qed.

Theorem scalar_board_store_preserves_controls s fetched translated :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  scalar_board_controls_preserved s (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros Hfetch Htranslate r Hin.
  rewrite (scalar_board_controls_through_clock _ r Hin).
  exact (scalar_board_controls_through_translation s fetched translated Hfetch Htranslate r Hin).
Qed.

Theorem scalar_board_load_preserves_controls s fetched translated rd value :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  scalar_board_controls_preserved s
    (tick_clock_state (successful_try_step_state (sail_xwrite translated rd value))).
Proof.
  intros Hfetch Htranslate r Hin.
  rewrite (scalar_board_controls_through_clock _ r Hin),
    (scalar_board_controls_through_xwrite _ _ _ r Hin).
  exact (scalar_board_controls_through_translation s fetched translated Hfetch Htranslate r Hin).
Qed.
