From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter SailPlainRamRead RamChunks MemMisaligned.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* A closed generated stage of [Sail.checked_mem_read] for a one-byte
   chunk: the successful branch of the generated loop body, with the actual
   [Sail.pmpCheck], [Sail.within_mmio_readable], [Sail.read_ram], and
   [update_subrange_vec_dec].  The loop's [add_vec_int] address is passed
   directly as [ca]; the two W2 chunks use [ca = pa] and
   [ca = advance pa 1]. *)

Definition mem_misaligned_checked_access := sail_plain_ram_access PlainData.

Definition mem_misaligned_checked_stage (priv : Privilege) (ca : paddr) (i : Z)
    (data : mword (8 * 2)) (finished : bool) : ST.M (mword (8 * 2) * bool * Z) :=
  ST.Defs.bind
    (Sail.pmpCheck (ST.Physaddr ca) 1 mem_misaligned_checked_access priv)
    (fun _ =>
      ST.Defs.bind
        (Sail.within_mmio_readable (ST.Physaddr ca) 1)
        (fun _ =>
          ST.Defs.bind
            (Sail.read_ram ST.Read_plain mem_misaligned_checked_access
              (ST.Physaddr ca) 1 false)
            (fun '(ram_data, _) =>
              ST.returnM
                (update_subrange_vec_dec data (8 * (i + 1) - 1) (8 * i)
                   (autocast ram_data),
                 (if i =? 1 then true else finished),
                 (if i =? 1 then i else i + 1))))).

Lemma mem_misaligned_checked_stage_run base size priv ca s ram i data finished tp tm :
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr ca) 1 mem_misaligned_checked_access priv)
    (s, ram) None (s, ram) tp ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr ca) 1)
    (s, ram) false (s, ram) tm ->
  range_contains base size ca W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (mem_misaligned_checked_stage priv ca i data finished)
      (s, ram)
      (update_subrange_vec_dec data (8 * (i + 1) - 1) (8 * i)
         (autocast (sail_plain_ram_payload ram ca W1)),
       (if i =? 1 then true else finished),
       (if i =? 1 then i else i + 1))
      (s, ram) tr.
Proof.
  intros Hp Hm Hr.
  pose proof (sail_read_plain_ram_exact base size PlainData ca W1 s ram Hr) as Hread.
  unfold mem_misaligned_checked_stage.
  eexists.
  eapply sail_run_bind; [exact Hp |].
  cbn beta.
  eapply sail_run_bind; [exact Hm |].
  cbn beta.
  eapply sail_run_bind; [exact Hread |].
  cbn beta.
  constructor.
Qed.

Corollary mem_misaligned_checked_stage_zero base size priv pa s ram data tp tm :
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 1 mem_misaligned_checked_access priv)
    (s, ram) None (s, ram) tp ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr pa) 1)
    (s, ram) false (s, ram) tm ->
  range_contains base size pa W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (mem_misaligned_checked_stage priv pa 0 data false)
      (s, ram)
      (update_subrange_vec_dec data 7 0
         (autocast (sail_plain_ram_payload ram pa W1)), false, 1)
      (s, ram) tr.
Proof.
  intros Hp Hm Hr.
  destruct (mem_misaligned_checked_stage_run base size priv pa s ram 0 data false
    tp tm Hp Hm Hr) as (tr & Hrun).
  exists tr.
  change (if 0 =? 1 then true else false) with false in Hrun.
  change (if 0 =? 1 then 0 else 0 + 1) with 1 in Hrun.
  change (8 * (0 + 1) - 1) with 7 in Hrun.
  change (8 * 0) with 0 in Hrun.
  exact Hrun.
Qed.

Corollary mem_misaligned_checked_stage_one base size priv pa s ram data tp tm :
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr (advance pa 1)) 1 mem_misaligned_checked_access priv)
    (s, ram) None (s, ram) tp ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr (advance pa 1)) 1)
    (s, ram) false (s, ram) tm ->
  range_contains base size (advance pa 1) W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (mem_misaligned_checked_stage priv (advance pa 1) 1 data false)
      (s, ram)
      (update_subrange_vec_dec data 15 8
         (autocast (sail_plain_ram_payload ram (advance pa 1) W1)), true, 1)
      (s, ram) tr.
Proof.
  intros Hp Hm Hr.
  destruct (mem_misaligned_checked_stage_run base size priv (advance pa 1)
    s ram 1 data false tp tm Hp Hm Hr) as (tr & Hrun).
  exists tr.
  change (1 =? 1) with true in Hrun.
  change (8 * (1 + 1) - 1) with 15 in Hrun.
  change (8 * 1) with 8 in Hrun.
  change (if 1 =? 1 then 1 else 1 + 1) with 1 in Hrun.
  exact Hrun.
Qed.

Theorem mem_misaligned_checked_two_stages_run base size priv pa s ram data
    tp0 tm0 tp1 tm1 :
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 1 mem_misaligned_checked_access priv)
    (s, ram) None (s, ram) tp0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr pa) 1)
    (s, ram) false (s, ram) tm0 ->
  range_contains base size pa W1 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr (advance pa 1)) 1 mem_misaligned_checked_access priv)
    (s, ram) None (s, ram) tp1 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr (advance pa 1)) 1)
    (s, ram) false (s, ram) tm1 ->
  range_contains base size (advance pa 1) W1 = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.bind
        (mem_misaligned_checked_stage priv pa 0 data false)
        (fun '(data1, _, _) =>
          mem_misaligned_checked_stage priv (advance pa 1) 1 data1 false))
      (s, ram)
      (update_subrange_vec_dec
         (update_subrange_vec_dec data 7 0
            (autocast (sail_plain_ram_payload ram pa W1)))
         15 8
         (autocast (sail_plain_ram_payload ram (advance pa 1) W1)),
       true, 1)
      (s, ram) tr.
Proof.
  intros Hp0 Hm0 Hr0 Hp1 Hm1 Hr1.
  destruct (mem_misaligned_checked_stage_zero base size priv pa s ram data tp0 tm0
    Hp0 Hm0 Hr0) as (tr0 & Hrun0).
  destruct (mem_misaligned_checked_stage_one base size priv pa s ram
    (update_subrange_vec_dec data 7 0
       (autocast (sail_plain_ram_payload ram pa W1))) tp1 tm1 Hp1 Hm1 Hr1)
    as (tr1 & Hrun1).
  exists (tr0 ++ tr1)%list.
  eapply sail_run_bind; [exact Hrun0 |].
  cbn beta.
  exact Hrun1.
Qed.

