(** * Successful execution of the generated Zaamo body at word and doubleword widths *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values Instances MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailPostlude
  Bitfield MemComposition AmoEquiv_Op AmoEquivRam.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance ST.Decidable_eq_amoop.
#[local] Existing Instance ST.Decidable_eq_ExecutionResult.

Local Lemma scalar_amo_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM (eq_refl true).
Proof. reflexivity. Qed.

Local Lemma scalar_amo_bind0 {E A} (m : ST.Defs.monad E unit) (n : ST.Defs.monad E A) :
  ST.Defs.bind0 m n = ST.Defs.bind m (fun _ => n).
Proof. reflexivity. Qed.

Local Lemma scalar_amo_skip_cas (op : AmoOp) :
  Instances.generic_eq (sail_amoop_of_vm op) ST.AMOCAS = false.
Proof. destruct op; reflexivity. Qed.

Local Lemma scalar_amo_succeed_flag :
  Instances.generic_eq Sail.RETIRE_SUCCESS Sail.RETIRE_SUCCESS = true.
Proof. reflexivity. Qed.

Local Lemma scalar_amo_before_disabled priv payload gva :
  Sail.match_memory_trigger_before priv payload gva = ST.returnM None.
Proof. unfold Sail.match_memory_trigger_before. rewrite SailPostlude.sail_sdtrig_disabled. reflexivity. Qed.

Local Lemma scalar_amo_after_disabled priv payload gva :
  Sail.match_memory_trigger_after priv payload gva = ST.returnM tt.
Proof. unfold Sail.match_memory_trigger_after. rewrite SailPostlude.sail_sdtrig_disabled. reflexivity. Qed.

Local Ltac scalar_amo_reduce :=
  repeat first
    [ progress cbn beta iota zeta
    | progress rewrite mr_lift_return
    | progress rewrite mr_bind_return
    | progress rewrite mr_bind_returnm
    | progress rewrite mr_seq_return
    | progress rewrite scalar_amo_bind0 ].

Local Ltac scalar_amo_lift_direct no_extra H :=
  first
    [ eapply run_lift_then_catch; [exact no_extra | exact H |]
    | eapply run_lift_then_catch2; [exact no_extra | exact H |]
    | eapply run_lift_then_catch3; [exact no_extra | exact H |]
    | eapply MemComposition.run_lift_then_catch4; [exact no_extra | exact H |] ].

Local Ltac scalar_amo_lift no_extra H :=
  first
    [ scalar_amo_lift_direct no_extra H
    | eapply MemComposition.sail_run_catch_bind_assoc;
      scalar_amo_lift_direct no_extra H
    | eapply MemComposition.sail_run_catch_bind_assoc;
      eapply MemComposition.sail_run_catch_bind_assoc;
      scalar_amo_lift_direct no_extra H ];
  scalar_amo_reduce.

(** The actual memory effects are ordered announce, read, and commit. The
    old value is returned to [rd] after the store succeeds. The register
    reads of [rs2] and the post-write privilege take place at their actual
    positions in the generated trace. *)
Theorem scalar_sail_execute_amo_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (op : AmoOp) aq rl rs1 rs2 rd width ai va pa pbmt pre_priv post_priv
    (loaded : mword (8 * width)) (source : word64)
    initial informed addressed translated announced read_state committed written
    ti ta tp ttranslate tea tread trsrc twr trd tpost :
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  let eff_priv := ST.AccessInfo_eff_privilege ai in
  let stored := sail_amo_stored sop loaded (@Sail.trunc 64 (8 * width) source) in
  (width = 4 \/ width = 8) ->
  Sail.is_aligned_vaddr va width = true ->
  sail_run handle (Sail.default_access_info access) initial ai informed ti ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    informed (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) addressed pre_priv addressed tp ->
  sail_run handle (Sail.translateAddr va access eff_priv)
    addressed (Values.Ok (pa, pbmt, tt)) translated ttranslate ->
  sail_run handle (Sail.mem_write_ea pa width eff_priv access pbmt (aq && rl) rl true)
    translated (Values.Ok tt) announced tea ->
  sail_run handle (Sail.mem_read access pbmt eff_priv pa width aq (aq && rl) true)
    announced (Values.Ok loaded) read_state tread ->
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) read_state source read_state trsrc ->
  sail_run handle (Sail.mem_write_value pa width stored eff_priv access pbmt (aq && rl) rl true)
    read_state (Values.Ok true) committed twr ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) (Sail.sign_extend' 64 loaded))
    committed tt written trd ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) written post_priv written tpost ->
  sail_run handle (Sail.execute_AMO sop aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd))
    initial Sail.RETIRE_SUCCESS written
    (ti ++ ta ++ tp ++ ttranslate ++ tea ++ tread ++ trsrc ++ twr ++ trd ++ tpost).
Proof.
  intros sop access eff_priv stored Hwidth Halign Hinfo Haddr Hpriv Htranslate Hannounce Hread
    Hsource Hwrite Hrd Hpost.
  unfold Sail.execute_AMO. fold access.
  assert (Hfits : Z.leb width Sail.xlen_bytes = true) by (destruct Hwidth as [-> | ->]; reflexivity).
  assert (Hassert : Z.leb width (Sail.xlen_bytes * 2) = true) by
    (destruct Hwidth as [-> | ->]; reflexivity).
  rewrite Hassert, scalar_amo_assert_true. scalar_amo_reduce.
  scalar_amo_lift no_extra Hinfo.
  scalar_amo_lift no_extra Haddr.
  scalar_amo_lift no_extra Hpriv.
  rewrite scalar_amo_before_disabled. scalar_amo_reduce.
  rewrite Halign. change (ST.not true) with false. scalar_amo_reduce.
  scalar_amo_lift no_extra Htranslate.
  scalar_amo_lift no_extra Hannounce.
  scalar_amo_lift no_extra Hread.
  rewrite Hfits. scalar_amo_reduce.
  scalar_amo_lift no_extra Hsource.
  unfold sop. rewrite scalar_amo_skip_cas.
  cbn [ST.Defs.and_boolM]. scalar_amo_reduce.
  lazymatch goal with
  | |- context [Sail.mem_write_value _ _ ?payload _ _ _ _ _ _] =>
      replace payload with stored by
        (symmetry; unfold stored; apply sail_sign_extend_identity)
  end.
  scalar_amo_lift no_extra Hwrite.
  try rewrite Hfits. scalar_amo_reduce.
  scalar_amo_lift no_extra Hrd.
  rewrite scalar_amo_succeed_flag. scalar_amo_reduce.
  rewrite <- (app_nil_r tpost).
  scalar_amo_lift no_extra Hpost.
  rewrite scalar_amo_after_disabled. scalar_amo_reduce. constructor.
Qed.

(** The width-specialized stored operands in the run theorem agree with the
    VM's symbolic AMO computation for each of the nine operations. *)
Lemma scalar_sail_amo_store_aw8 op (loaded source : word64) :
  @sail_amo_stored (sail_amoop_of_vm op) 64 loaded (@Sail.trunc 64 64 source) =
  eval_amo AW8 op loaded source.
Proof.
  change (@sail_amo_stored (sail_amoop_of_vm op) 64 loaded (bv_extract 0 64 source) =
    eval_amo AW8 op loaded source).
  rewrite extract_all. apply sail_amo_stored_aw8, vm_amoop_of_sail_amoop.
Qed.

Lemma scalar_sail_amo_store_aw4 op (loaded source : word64) :
  sail_amo_stored (sail_amoop_of_vm op) (@Sail.trunc 64 32 loaded) (@Sail.trunc 64 32 source) =
  bv_extract 0 32 (eval_amo AW4 op loaded source).
Proof.
  change (@sail_amo_stored (sail_amoop_of_vm op) 32 (bv_extract 0 32 loaded) (bv_extract 0 32 source) =
    bv_extract 0 32 (eval_amo AW4 op loaded source)).
  apply sail_amo_stored_aw4_low, vm_amoop_of_sail_amoop.
Qed.

Lemma scalar_sail_amo_return_aw8 (loaded : word64) :
  @Sail.sign_extend' 64 64 loaded = vm_amo_return AW8 loaded.
Proof. exact (sail_amo_return_agrees AW8 loaded). Qed.

Lemma scalar_sail_amo_return_aw4 (loaded : word64) :
  Sail.sign_extend' 64 (@Sail.trunc 64 32 loaded) = vm_amo_return AW4 loaded.
Proof. exact (sail_amo_return_agrees AW4 loaded). Qed.
