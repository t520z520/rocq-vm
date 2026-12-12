(** * One concrete raw RORI word bridges the generated and source decoders. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  IrqEquivTimerProfile XRegBridge
  ScalarAccessBoardBitmanip ScalarAccessBoardExactPmaZbbZbs.
From RocqVMProofs.SailEquiv Require Import SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition rori5_x5_word := Z_to_bv 32 0x6052d293.
Local Definition rori5_x5_fixture :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.
Local Definition rori5_x5_decode_handler : effect_handler_on unit :=
  fun A oc _ =>
    match oc with
    | SI.RegRead (ST.R_bitvector_64 ST.misa) _ => Some (rva20s64_misa, tt)
    | _ => None
    end.
Local Definition rori5_x5_sail_instruction :=
  ST.RORI (Z_to_bv 6 5, ST.Regidx (Z_to_bv 5 5), ST.Regidx (Z_to_bv 5 5)).
Local Definition rori5_x5_run :=
  run_sail 1024 rori5_x5_decode_handler (Sail.ext_decode rori5_x5_word) tt.
Local Definition rori5_x5_decode_trace :
  list (SI.iEvent (fun _ => ST.exception)) :=
  [].

Example rori5_x5_generated_decode_run :
  rori5_x5_run =
    inl (rori5_x5_sail_instruction, tt, rori5_x5_decode_trace).
Proof.
  unfold rori5_x5_run, rori5_x5_decode_trace. vm_compute.
  repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
Qed.

Lemma rori5_x5_generated_decode_run_sail :
  sail_run rori5_x5_decode_handler (Sail.ext_decode rori5_x5_word)
    tt rori5_x5_sail_instruction tt rori5_x5_decode_trace.
Proof. apply (run_sail_sound _ _ _ _ _ _ _ rori5_x5_generated_decode_run). Qed.

Lemma scalar_exact_board_rori5_x5_generated_decoder s :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  scalar_exact_board_bitmanip_decoded s rori5_x5_word
    (Z_to_bv 5 5)
    (I_BitmanipImm BmROR (Z_to_bv 5 5) (Z_to_bv 5 5) (zext64 (Z_to_bv 6 5)))
    (ST.RORI (Z_to_bv 6 5, ST.Regidx (Z_to_bv 5 5), ST.Regidx (Z_to_bv 5 5)))
    (fun h => eval_bitmanip_bin BmROR (read_xreg h (Z_to_bv 5 5))
      (zext64 (Z_to_bv 5 5))).
Proof.
  intros Hmisa.
  split.
  - exists (Z_to_bv 5 5). constructor.
  - split.
    + vm_compute. repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
    + exists rori5_x5_fixture, rori5_x5_decode_trace. split.
      * unfold rori5_x5_fixture. now rewrite register_lookup_set_same, Hmisa.
      * split.
        -- eapply (sail_run_embed rori5_x5_decode_handler
             (with_registers reject_effects) (fun _ => rori5_x5_fixture)).
           ++ intros U oc st v st' Hagree.
              destruct oc; cbn [rori5_x5_decode_handler] in Hagree; try discriminate.
              destruct reg; cbn [rori5_x5_decode_handler] in Hagree; try discriminate.
              destruct r; cbn [rori5_x5_decode_handler] in Hagree; try discriminate.
              inversion Hagree; subst. cbn [with_registers reject_effects].
              unfold rori5_x5_fixture.
              rewrite register_lookup_set_same. reflexivity.
           ++ exact rori5_x5_generated_decode_run_sail.
        -- vm_compute. repeat constructor.
Qed.
