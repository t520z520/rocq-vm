(** * Configuration needed by concrete-board translation and fetch *)
From Stdlib Require Import List NArith.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge
  IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessPointerMask
  ScalarAccessBootPma ScalarAccessBoardControls.

Import ListNotations.

Record scalar_board_sv39_controls (s : ST.regstate) : Prop := {
  scalar_board_sv39_pma :
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions;
  scalar_board_sv39_htif :
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  scalar_board_sv39_ukte :
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1%N 0%N;
  scalar_board_sv39_sse :
    Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
      MachineWord.N_to_word 1%N 0%N;
  scalar_board_sv39_pbmte :
    Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
      MachineWord.N_to_word 1%N 0%N
}.

Lemma scalar_board_sv39_controls_frame s s' :
  scalar_board_controls_preserved s s' ->
  scalar_board_sv39_controls s ->
  scalar_board_sv39_controls s'.
Proof.
  intros Hframe [Hpma Hhtif Hukte Hsse Hpbmt].
  constructor; rewrite Hframe by (simpl; tauto); assumption.
Qed.

Lemma scalar_board_controls_frame_pmm s s' priv :
  scalar_board_controls_preserved s s' ->
  scalar_pmm_disabled s priv ->
  scalar_pmm_disabled s' priv.
Proof.
  intros Hframe Hdisabled. destruct priv; simpl in *;
    rewrite Hframe by (simpl; tauto); exact Hdisabled.
Qed.

Lemma scalar_board_controls_through_irq_sample s :
  scalar_board_controls_preserved s (sample_retirement_state (sail_mip_before_callback s)).
Proof.
  intros r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction;
    rewrite sample_retirement_lookup_other by reflexivity;
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup.
Qed.
