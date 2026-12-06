(** * The generated store-conditional paths after address translation *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun LrScEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_sc_reservation_gate {S} (handle : effect_handler_on S) pa state matched tmatch :
  sail_run handle (Sail.match_reservation (Sail.bits_of_physaddr pa)) state matched state tmatch ->
  sail_run handle (ST.Defs.and_boolM (ST.returnM true)
    (ST.Defs.bind (Sail.match_reservation (Sail.bits_of_physaddr pa))
      (fun result => ST.returnM (negb result))))
    state (negb matched) state tmatch.
Proof.
  intro Hmatch. unfold ST.Defs.and_boolM.
  rewrite bind_returnM_lrsc. cbn beta iota.
  rewrite <- (app_nil_r tmatch).
  eapply sail_run_bind; [exact Hmatch|constructor].
Qed.

(** A failed reservation still performs the physical permission checks.
    It does not announce a write or change memory. *)
Theorem sail_sc_translate_and_write_miss {S} (handle : effect_handler_on S)
    va (pa : ST.physaddr) pbmt (w : AccessWidth) aq rl ai
    (data : mword (8 * width_bytes_Z w)) state translated info tva tmatch tpolicy :
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let width := width_bytes_Z w in
  let priv := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translateAddr va kind priv)
    state (Values.Ok (pa, pbmt, tt)) translated tva ->
  sail_run handle (Sail.match_reservation (Sail.bits_of_physaddr pa))
    translated false translated tmatch ->
  sail_run handle (Sail.phys_access_check kind pbmt priv pa width true)
    translated (Values.Ok info) translated tpolicy ->
  sail_run handle (Sail.translate_and_write_value va width data kind ai (aq && rl) rl true)
    state (Values.Ok false) translated (tva ++ tmatch ++ tpolicy).
Proof.
  intros kind width priv Htranslate Hmatch Hpolicy.
  unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate|].
  cbn beta iota zeta.
  eapply sail_run_bind;
    [exact (sail_sc_reservation_gate handle pa translated false tmatch Hmatch)|].
  cbn beta iota zeta.
  rewrite <- (app_nil_r tpolicy).
  eapply sail_run_bind; [exact Hpolicy|constructor].
Qed.

(** A matching reservation takes the announced and committed write path.
    The two effect runs determine the outgoing state and store result. *)
Theorem sail_sc_translate_and_write_match {S} (handle : effect_handler_on S)
    va (pa : ST.physaddr) pbmt (w : AccessWidth) aq rl ai
    (data : mword (8 * width_bytes_Z w)) state translated announced final result tva tmatch tea tw :
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let width := width_bytes_Z w in
  let priv := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translateAddr va kind priv)
    state (Values.Ok (pa, pbmt, tt)) translated tva ->
  sail_run handle (Sail.match_reservation (Sail.bits_of_physaddr pa))
    translated true translated tmatch ->
  sail_run handle (Sail.mem_write_ea pa width priv kind pbmt (aq && rl) rl true)
    translated (Values.Ok tt) announced tea ->
  sail_run handle (Sail.mem_write_value pa width data priv kind pbmt (aq && rl) rl true)
    announced (Values.Ok result) final tw ->
  sail_run handle (Sail.translate_and_write_value va width data kind ai (aq && rl) rl true)
    state (Values.Ok result) final (tva ++ tmatch ++ tea ++ tw).
Proof.
  intros kind width priv Htranslate Hmatch Hannounce Hwrite.
  unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate|].
  cbn beta iota zeta.
  eapply sail_run_bind;
    [exact (sail_sc_reservation_gate handle pa translated true tmatch Hmatch)|].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hannounce|].
  cbn beta iota zeta.
  rewrite <- (app_nil_r tw).
  eapply sail_run_bind; [exact Hwrite|constructor].
Qed.

Theorem scalar_sail_board_sc_match_reservation board s mem rsrv pa :
  let cfg := board_to_platform_cfg board 0 in
  cfg_rsrv_exp cfg = 3%N ->
  R_sail_reservation rsrv s ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.match_reservation pa)
    (s, mem) (reservation_matches cfg rsrv pa) (s, mem) trace.
Proof.
  intros cfg Hgranule Hrelated.
  destruct (sail_match_reservation_runs cfg rsrv s pa Hgranule Hrelated) as [trace Hrun].
  exists trace. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.
