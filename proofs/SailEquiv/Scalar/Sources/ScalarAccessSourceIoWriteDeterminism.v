(** * Determinism of source write chunks and ranges served by RAM *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamWriteDeterminism.

Import ListNotations.

Lemma scalar_write_io_chunks_head pa w allowed rest bytes txns fault :
  scalar_write_io_chunks ((pa, w, allowed) :: rest) bytes txns fault ->
  exists reply tail,
    txns = (BusStore pa w (le_bytes_to_word64 (firstn (width_bytes w) bytes)), reply) :: tail /\
    match reply with
    | BusFault => tail = [] /\ fault = Some pa
    | BusOk _ => scalar_write_io_chunks rest (skipn (width_bytes w) bytes) tail fault
    end.
Proof.
  intro Hwrite.
  inversion Hwrite as [|pa' w' rest' bytes'|pa' w' rest' bytes' reply writes result n Hwrite']; subst.
  - exists BusFault, []. repeat split; reflexivity.
  - exists (BusOk reply), writes. split; [reflexivity|exact Hwrite'].
Qed.

Lemma scalar_write_io_chunks_ram_deterministic base size checks bytes before txns1 txns2
    fault1 fault2 after1 after2 :
  scalar_write_io_chunks checks bytes txns1 fault1 ->
  scalar_write_io_chunks checks bytes txns2 fault2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ fault1 = fault2 /\ after1 = after2.
Proof.
  revert bytes before txns1 txns2 fault1 fault2 after1 after2.
  induction checks as [|[[pa w] allowed] rest IH];
    intros bytes before txns1 txns2 fault1 fault2 after1 after2 Hleft Hright Hbus1 Hbus2.
  - inversion Hleft; inversion Hright; subst.
    inversion Hbus1; inversion Hbus2; subst. repeat split; reflexivity.
  - destruct (scalar_write_io_chunks_head pa w allowed rest bytes txns1 fault1 Hleft)
      as (reply1 & tail1 & -> & Htail1).
    destruct (scalar_write_io_chunks_head pa w allowed rest bytes txns2 fault2 Hright)
      as (reply2 & tail2 & -> & Htail2).
    inversion Hbus1 as [|req1 resp1 rest1 ram1 mid1 final1 Hhead1 Hsuffix1]; subst.
    inversion Hbus2 as [|req2 resp2 rest2 ram2 mid2 final2 Hhead2 Hsuffix2]; subst.
    destruct (scalar_ram_bus_step_deterministic _ _ _ _ _ _ _ _ Hhead1 Hhead2)
      as (Hreply & Hmid).
    subst reply2 mid2.
    destruct reply1 as [value|].
    + destruct (IH (skipn (width_bytes w) bytes) mid1 tail1 tail2 fault1 fault2 after1 after2
        Htail1 Htail2 Hsuffix1 Hsuffix2) as (Htxns & Hfault & Hmemory).
      subst tail2 fault2 after2. repeat split; reflexivity.
    + destruct Htail1 as [-> ->]. destruct Htail2 as [-> ->].
      inversion Hsuffix1; inversion Hsuffix2; subst. repeat split; reflexivity.
Qed.

Lemma scalar_ram_write_trace_split base size prefix suffix before after :
  bus_txns_step (ram_bus_step base size) (prefix ++ suffix) before after ->
  exists mid, bus_txns_step (ram_bus_step base size) prefix before mid /\
    bus_txns_step (ram_bus_step base size) suffix mid after.
Proof.
  revert before after.
  induction prefix as [|[req reply] rest IH]; intros before after Hrun.
  - exists before. split; [constructor|exact Hrun].
  - inversion Hrun as [|req' reply' tail before' next after' Hhead Htail]; subst.
    destruct (IH next after Htail) as (mid & Hprefix & Hsuffix).
    exists mid. split; [econstructor; eassumption|exact Hsuffix].
Qed.

Theorem scalar_write_range_ram_deterministic base size attrs checks sbuf pa len bytes
    txns1 txns2 result1 result2 before after1 after2 :
  scalar_write_range attrs checks sbuf pa len bytes txns1 result1 ->
  scalar_write_range attrs checks sbuf pa len bytes txns2 result2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ result1 = result2 /\ after1 = after2.
Proof.
  unfold scalar_write_range.
  destruct (pma_mem_type attrs) eqn:Hattrs.
  - intros [-> ->] [-> ->] Hbus1 Hbus2.
    repeat split. exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2).
  - intros (fault1 & writes1 & Hwrites1 & -> & ->) (fault2 & writes2 & Hwrites2 & -> & ->) Hbus1 Hbus2.
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hbus1) as (mid1 & Hdrain1 & Hwrite1).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hbus2) as (mid2 & Hdrain2 & Hwrite2).
    pose proof (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hdrain1 Hdrain2) as Hmid.
    subst mid2.
    destruct (scalar_write_io_chunks_ram_deterministic base size checks (firstn len bytes)
      mid1 writes1 writes2 fault1 fault2 after1 after2 Hwrites1 Hwrites2 Hwrite1 Hwrite2)
      as (Hwrites & Hfault & Hmemory).
    subst writes2 fault2 after2. repeat split; reflexivity.
Qed.
