(** Generic, provider-free certificate for state-dependent instruction paths.
    This companion deliberately knows nothing about RAM outcomes, Sail runs,
    or concrete instruction families.  Concrete encodings only need to prove
    [control_flow_certificate] for their pure successor functions. *)
From Stdlib Require Import List.
Import ListNotations.

Section PureControlFlowCertificate.
  Context {Ram Hart Pmp Step PC : Type}.
  Variable hart_pc : Hart -> PC.
  Variable next_pc : Ram -> Hart -> Step -> PC.
  Variable next_hart : Ram -> Hart -> Step -> Hart.
  Variable head_ok : Ram -> Pmp -> Hart -> Step -> Prop.

  Fixpoint control_flow_certificate (ram : Ram) (pmp : Pmp)
      (h : Hart) (steps : list Step) : Prop :=
    match steps with
    | [] => True
    | x :: xs =>
        head_ok ram pmp h x /\
        hart_pc (next_hart ram h x) = next_pc ram h x /\
        control_flow_certificate ram pmp (next_hart ram h x) xs
    end.

  Fixpoint control_flow_path (ram : Ram) (h : Hart) (steps : list Step)
      : list (Hart * Step) :=
    match steps with
    | [] => []
    | x :: xs => (h, x) :: control_flow_path ram (next_hart ram h x) xs
    end.

  (** The first [n] path guards are available without any round provider. *)
  Lemma control_flow_certificate_head_at_each_step :
    forall ram pmp h steps,
      control_flow_certificate ram pmp h steps ->
      Forall (fun '(here, x) => head_ok ram pmp here x)
        (control_flow_path ram h steps).
  Proof.
    intros ram pmp h steps. revert h.
    induction steps as [|x xs IH]; intros h Hcert; cbn.
    - constructor.
    - destruct Hcert as (Hhead & _ & Htail).
      constructor; [exact Hhead|].
      apply IH. exact Htail.
  Qed.

  (** Canonical one-step extension.  Encoding/decode proofs can build the
      recursive certificate incrementally, before importing any execution
      provider. *)
  Lemma control_flow_certificate_cons ram pmp h x xs :
    head_ok ram pmp h x ->
    hart_pc (next_hart ram h x) = next_pc ram h x ->
    control_flow_certificate ram pmp (next_hart ram h x) xs ->
    control_flow_certificate ram pmp h (x :: xs).
  Proof. intros; cbn; auto. Qed.
End PureControlFlowCertificate.
