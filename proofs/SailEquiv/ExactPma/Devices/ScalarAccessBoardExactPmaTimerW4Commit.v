(** * Invert the committed exact-board W4 CLINT timer effect at native word addresses *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMsipRoute
  ClintEquiv_TimerW4Store AmoEquiv_Op.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaMsipStore
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintWordStore
  ScalarAccessBoardExactPmaMsipWordStoreRound ScalarAccessBoardExactPmaTimerOutcome.

Open Scope Z_scope.

Lemma scalar_store_payload_w4_zero_extend32 (data : word32) :
  scalar_store_payload W4 (zext64 data) = data.
Proof.
  unfold scalar_store_payload, zext64.
  change (bv_extract 0 32 (bv_zero_extend 64 data) = data).
  apply bv_extract_zero_extend32.
Qed.

(** The transaction payload is the 64-bit bus value.  At the accepted MSIP
    word address that value is committed as-is; at mtimecmp[31:0] the source
    register update uses its W4 projection. *)
Lemma scalar_exact_board_timer_effect_w4_commit sys pa payload written :
  scalar_exact_board_timer_effect sys
    (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) written ->
  pa = scalar_clint_word_address ScalarClintWordMsip0 \/
  pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false) ->
    written = scalar_source_write_msip0 sys
      (zext64 (scalar_store_payload W4 payload)) \/
  written = scalar_source_write_clint_timer_word true false sys
    (scalar_store_payload W4 payload).
Proof.
  intros Heffect Hpa.
  inversion Heffect; subst; simpl in *; try discriminate.
  all: try (left; rewrite scalar_store_payload_w4_zero_extend32; reflexivity).
  right. destruct Hpa as [Haddr | Haddr].
  - destruct compare, high; cbn [scalar_clint_word_address
      sail_clint_timer_word_store_pa] in Haddr; discriminate.
  - destruct compare, high; cbn [scalar_clint_word_address
      sail_clint_timer_word_store_pa] in Haddr; try discriminate.
    inversion Haddr; subst.
    rewrite scalar_store_payload_w4_zero_extend32.
    reflexivity.
Qed.

(** Preserve the address/result correlation for callers that need to choose
    the committed CLINT update from the successful physical fragment. *)
Lemma scalar_exact_board_timer_effect_w4_commit_at_address sys pa payload written :
  scalar_exact_board_timer_effect sys
    (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) written ->
  pa = scalar_clint_word_address ScalarClintWordMsip0 \/
  pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false) ->
  written = if decide (pa = scalar_clint_word_address ScalarClintWordMsip0)
    then scalar_source_write_msip0 sys (zext64 (scalar_store_payload W4 payload))
    else scalar_source_write_clint_timer_word true false sys
      (scalar_store_payload W4 payload).
Proof.
  intros Heffect Hpa.
  inversion Heffect; subst; simpl in *; try discriminate.
  all: try (cbn [scalar_clint_word_address scalar_board_msip0_write_pa];
    rewrite decide_True by reflexivity;
    rewrite scalar_store_payload_w4_zero_extend32; reflexivity).
  destruct Hpa as [Hmsip | Htimer].
    + destruct compare, high;
        cbn [scalar_clint_word_address scalar_board_msip0_write_pa
          sail_clint_timer_word_store_pa] in Hmsip; discriminate.
    + destruct compare, high;
        cbn [scalar_clint_word_address sail_clint_timer_word_store_pa] in Htimer;
        try discriminate.
      cbn [scalar_clint_word_address scalar_board_msip0_write_pa
        sail_clint_timer_word_store_pa].
      rewrite decide_False by (cbn [scalar_board_msip0_write_pa
        sail_clint_timer_word_store_pa]; discriminate).
      rewrite scalar_store_payload_w4_zero_extend32.
      reflexivity.
Qed.
