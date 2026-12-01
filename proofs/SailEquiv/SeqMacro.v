From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import StoreBuffer.

Import ListNotations.

Definition hart_event_txns (ev : HartEvent) : list BusTxn :=
  match ev with HInternal => [] | HBus ts => ts end.

Section SeqMacro.
  Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).
  Context {B : Type} (bus : BusSlaveRel B).

  (* At an empty-buffer boundary a bus step cannot be Step_SbufDrain.
     For HInternal, select the two architectural rules explicitly, rather
     than filtering by state equality (eviction itself can be a no-op). *)
  Inductive hart_boundary_action : HartState -> HartEvent -> HartState -> Prop :=
  | BoundaryBus h ts h' :
      hart_step cfg irqs mtime h (HBus ts) h' ->
      hart_boundary_action h (HBus ts) h'
  | BoundaryInterrupt h irq :
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
      hart_boundary_action h HInternal
        (apply_trap h true (interrupt_code irq)
          (Z_to_bv 64 0))
  | BoundaryWake h :
      hart_wait h = true ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      pending_interrupts (hart_csr h) irqs mtime <>
        Z_to_bv 64 0 ->
      hart_boundary_action h HInternal (set_wait h false).

  Lemma hart_boundary_action_sound h ev h' :
    hart_boundary_action h ev h' -> hart_step cfg irqs mtime h ev h'.
  Proof. destruct 1; eauto using Step_Interrupt, Step_WfiWake. Qed.

  (* Cache coherence and TLB correspondence are external invariants on
     related boundaries, not permissions to fabricate bus responses. *)
  Inductive hart_seq_macro_step :
      HartState -> B -> list BusTxn -> HartState -> B -> Prop :=
  | SeqMacro h b ev h1 b1 b2 :
      hart_sbuf h = [] ->
      hart_boundary_action h ev h1 ->
      bus_txns_step bus (hart_event_txns ev) b b1 ->
      bus_txns_step bus (map drain_txn (hart_sbuf h1)) b1 b2 ->
      hart_seq_macro_step h b
        (hart_event_txns ev ++ map drain_txn (hart_sbuf h1)) (set_sbuf h1 []) b2.

  (* Underlying hart/bus execution on the paired state. Each micro-step
     consumes exactly its own bus responses; internal steps have [].
     This is not a full QEMU sys_step or a scheduler. *)
  Inductive paired_steps :
      HartState -> B -> list BusTxn -> HartState -> B -> Prop :=
  | PairedDone h b : paired_steps h b [] h b
  | PairedNext h b ev h1 b1 ts h2 b2 :
      hart_step cfg irqs mtime h ev h1 ->
      bus_txns_step bus (hart_event_txns ev) b b1 ->
      paired_steps h1 b1 ts h2 b2 ->
      paired_steps h b (hart_event_txns ev ++ ts) h2 b2.

  Local Lemma singleton_steps_are_paired h ts h' :
    singleton_bus_trace cfg irqs mtime h ts h' ->
    forall b b', bus_txns_step bus ts b b' -> paired_steps h b ts h' b'.
  Proof.
    induction 1 as [h | h [req resp] ts h1 h2 Hstep Hrest IH];
      intros b b' Hbus; inversion Hbus; subst.
    - constructor.
    - change ((req, resp) :: ts) with (hart_event_txns (HBus [(req, resp)]) ++ ts).
      eapply PairedNext; [exact Hstep | | eapply IH; eassumption].
      econstructor; [eassumption | constructor].
  Qed.

  Theorem hart_seq_macro_step_sound h b ts h' b' :
    hart_seq_macro_step h b ts h' b' ->
    paired_steps h b ts h' b' /\ hart_sbuf h' = [].
  Proof.
    destruct 1 as [h b ev h1 b1 b2 Hempty Haction Hbus Hdrain].
    split; [|reflexivity].
    eapply PairedNext with (ev := ev) (h1 := h1) (b1 := b1).
    - now apply hart_boundary_action_sound.
    - exact Hbus.
    - eapply singleton_steps_are_paired; [apply drain_buffer | exact Hdrain].
  Qed.
End SeqMacro.
