(** Compare with the standalone xv6iris TsoMem litmus model, not the
    full Sail machine. A single aligned word write is one message. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From xv6iris Require Import TsoMem.
Import ListNotations.
Local Definition zero : image := fun _ => Some (Z_to_bv 8 0).
Local Definition a := 0x80000000%Z.
Local Definition bytes := map (Z_to_bv 8) [0x44%Z; 0x33%Z; 0x22%Z; 0x11%Z].
Local Definition log1 := [WMsg a bytes 0].
Local Definition seen t := tso_read_bytes zero log1 1 t a 4.

Theorem old_or_new t :
  t <= length log1 ->
  seen t = repeat (Some (Z_to_bv 8 0)) 4 \/ seen t = map (@Some _) bytes.
Proof.
  destruct t as [|[|t]]; intro H.
  - left. vm_compute. reflexivity.
  - right. vm_compute. reflexivity.
  - cbn in H. lia.
Qed.

(** At an unchanged instruction floor of zero, the newer view and then
    the older view are both choices for a non-authoring agent. *)
Theorem instruction_view_choices :
  0 <= 1 <= length log1 /\ 0 <= 0 <= length log1 /\
  seen 1 = map (@Some _) bytes /\ seen 0 = repeat (Some (Z_to_bv 8 0)) 4.
Proof. repeat split; vm_compute; auto. Qed.
Print Assumptions old_or_new.
Print Assumptions instruction_view_choices.
