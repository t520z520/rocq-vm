From Stdlib Require Import List ZArith Lia Bool Ring.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter SailPlainRamRead RamChunks SailCheckedRamRead MemMisaligned
  MemMisalignedChecked Bitfield.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Local Lemma add_addr_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma untilMT'_unfold {E Vars} (limit : Z) (vars : Vars)
    (cond : Vars -> ST.Defs.monad E bool)
    (body : Vars -> ST.Defs.monad E Vars)
    (acc : Acc (Zwf.Zwf 0) limit) :
  ST.Defs.untilMT' limit vars cond body acc =
  match Z_ge_dec limit 0 with
  | left H =>
      ST.Defs.bind (body vars) (fun vars' =>
        ST.Defs.bind (cond vars') (fun b =>
          if b then ST.Defs.returnm vars' else
            ST.Defs.untilMT' (limit - 1) vars' cond body
              (ST.Defs._limit_reduces acc H)))
  | right _ => ST.Defs.fail "Termination limit reached"
  end.
Proof.
  destruct acc as [acc]. cbn [ST.Defs.untilMT']. reflexivity.
Qed.

Local Lemma add_one (pa : paddr) : @add_vec_int 64 pa 1 = bv_add_Z pa 1.
Proof.
  change (bv_add pa (Z_to_bv 64 1) = bv_add_Z pa 1).
  apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity.
Qed.

Local Lemma assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma run_lift_then_catch4 {S A B C D R} (handler : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handler T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (h : C -> ST.MR R D)
    (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handler m s a sm tm ->
  sail_run handler (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k))
    sm r s' tk ->
  sail_run handler (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc fx st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

(* The generated two-iteration [checked_mem_read] loop for a W2 misaligned
   access whose split is (2,1).  The PMA result is [info]; the two physical
   addresses [pa] and [advance pa 1] each pass the generated PMP and MMIO
   checks and perform one real plain RAM read.  The loop assembles the two
   bytes into the final 16-bit word. *)
Theorem sail_checked_mem_read_w2_misaligned_from_checks base size
    (p : PlainRamReadPurpose) (pbmt : ST.page_based_mem_type)
    (priv : ST.Privilege) (pa : paddr) (s : ST.regstate) (ram : RamState)
    (info : ST.Phys_Mem_Access_Info) t_pma tp0 tm0 tr0 tp1 tm1 tr1 :
  let access := sail_plain_ram_access p in
  let addr := ST.Physaddr pa in
  sail_run (registers_and_ram_reads base size)
    (Sail.check_pma_with_pmp_priority access pbmt priv addr 2 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 2
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 1) ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 1 access priv)
    (s, ram) None (s, ram) tp0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr pa) 1)
    (s, ram) false (s, ram) tm0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.read_ram ST.Read_plain access (ST.Physaddr pa) 1 false)
    (s, ram) (sail_plain_ram_payload ram pa W1, tt) (s, ram) tr0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr (advance pa 1)) 1 access priv)
    (s, ram) None (s, ram) tp1 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr (advance pa 1)) 1)
    (s, ram) false (s, ram) tm1 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.read_ram ST.Read_plain access (ST.Physaddr (advance pa 1)) 1 false)
    (s, ram) (sail_plain_ram_payload ram (advance pa 1) W1, tt) (s, ram) tr1 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.checked_mem_read access pbmt priv addr 2 false false false false)
      (s, ram)
      (Values.Ok
        (autocast
          (@update_subrange_vec_dec 16
            (@update_subrange_vec_dec 16 (Sail.zeros' 16) 7 0
               (autocast (sail_plain_ram_payload ram pa W1)))
            15 8 (autocast (sail_plain_ram_payload ram (advance pa 1) W1))),
         tt))
      (s, ram) tr.
Proof.
  intros access addr Hpma Hsplit Hpmp0 Hmmio0 Hread0 Hpmp1 Hmmio1 Hread1.
  subst addr.
  eexists.
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded Z_ge_dec].
  destruct (Z_ge_dec 2 0) as [Hge|Hlt]; [|exfalso; lia].
  cbn beta iota zeta.
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  replace (0 * 1)%Z with 0%Z by reflexivity.
  rewrite add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp0 |].
  cbn beta iota zeta.
  rewrite mr_seq_return.
  cbn [Sail.bits_of_physaddr].
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio0 |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4; [intros; reflexivity | exact Hread0 |].
  cbn beta iota zeta.
  rewrite mr_bind_return.
  replace (2 - 1)%Z with 1%Z by reflexivity.
  replace (8 * 2 * 1)%Z with 16%Z by reflexivity.
  replace (8 * (0 + 1) * 1 - 1)%Z with 7%Z by reflexivity.
  replace (8 * 0 * 1)%Z with 0%Z by reflexivity.
  cbn beta iota zeta.
  change (if 0 =? 2 - 1 then (true, 0) else (false, 0 + 1)) with (false, 1).
  cbn beta iota zeta.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  rewrite untilMT'_unfold.
  cbn beta iota zeta.
  destruct (Z_ge_dec (2 - 1) 0) as [Hge1|Hlt1]; [|exfalso; lia].
  cbn beta iota zeta.
  try rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  replace (1 * 1)%Z with 1%Z by reflexivity.
  rewrite add_one.
  change (bv_add_Z pa 1) with (advance pa 1).
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp1 |].
  cbn beta iota zeta.
  rewrite mr_seq_return.
  change (Sail.bits_of_physaddr (ST.Physaddr (advance pa 1))) with (advance pa 1).
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio1 |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4; [intros; reflexivity | exact Hread1 |].
  cbn beta iota zeta.
  rewrite mr_bind_return.
  change (if 1 =? 2 - 1 then (true, 1) else (false, 1 + 1)) with (true, 1).
  cbn beta iota zeta.
  constructor.
Qed.

Local Lemma bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma concat_zero_hi n (z : bv 0) (v : bv n) :
  bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned, Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.

Local Lemma concat_zero_lo n (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned, Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma two_slice_updates_pack (b0 b1 : bv 8) :
  @update_subrange_vec_dec 16
    (@update_subrange_vec_dec 16 (Sail.zeros' 16) 7 0 b0) 15 8 b1 =
  bv_concat 16 b1 b0.
Proof.
  unfold update_subrange_vec_dec; rewrite !autocast_refl;
    unfold to_word_idx; rewrite !MachineWord.cast_idx_refl;
    unfold MachineWord.update_slice, MachineWord.slice.
  rewrite concat_zero_hi.
  rewrite (extract_concat_low 8 8), extract_all by (vm_compute; congruence).
  rewrite concat_zero_lo.
  replace ((MachineWord.Z_idx 8 + MachineWord.Z_idx (15 - (8 - 1)))%N)
    with 16%N by reflexivity.
  reflexivity.
Qed.

Local Lemma little_endian_cons8 (b : bv 8) bs :
  little_endian_to_bv 8 (b :: bs) =
    little_endian_to_bv 8 bs * 256 + bv_unsigned b.
Proof.
  change (Z.lor (bv_unsigned b) (Z.shiftl (little_endian_to_bv 8 bs) 8) =
    little_endian_to_bv 8 bs * 256 + bv_unsigned b).
  rewrite Z.lor_comm.
  replace (Z.shiftl (little_endian_to_bv 8 bs) 8)
    with (Z.shiftl (little_endian_to_bv 8 bs) (Z.of_N 8)) by reflexivity.
  rewrite lor_shift_add.
  change (2 ^ Z.of_N 8) with 256. reflexivity.
Qed.

Local Lemma little_endian_nil8 : little_endian_to_bv 8 [] = 0.
Proof. unfold little_endian_to_bv. cbn. reflexivity. Qed.

Local Lemma little_endian_single8 (b : bv 8) :
  little_endian_to_bv 8 [b] = bv_unsigned b.
Proof.
  rewrite little_endian_cons8, little_endian_nil8.
  ring.
Qed.

Local Lemma payload_two_bytes ram pa :
  bv_concat 16
    (Z_to_bv 8 (little_endian_to_bv 8 (mem_read_bytes ram (advance pa 1) 1)))
    (Z_to_bv 8 (little_endian_to_bv 8 (mem_read_bytes ram pa 1)))
  = Z_to_bv 16 (little_endian_to_bv 8 (mem_read_bytes ram pa 2)).
Proof.
  change (mem_read_bytes ram pa 2) with (mem_read_bytes ram pa (1 + 1)%nat).
  rewrite mem_read_bytes_append.
  remember (mem_read_bytes ram pa 1) as l0 eqn:E0.
  remember (mem_read_bytes ram (advance pa 1) 1) as l1 eqn:E1.
  assert (H0 : length l0 = 1%nat) by (subst l0; apply length_mem_read_bytes).
  assert (H1 : length l1 = 1%nat) by (subst l1; apply length_mem_read_bytes).
  destruct l0 as [|b0 l0]; [cbn in H0; discriminate|].
  destruct l0 as [|b0' l0]; [|cbn in H0; discriminate].
  destruct l1 as [|b1 l1]; [cbn in H1; discriminate|].
  destruct l1 as [|b1' l1]; [|cbn in H1; discriminate].
  cbn [app].
  rewrite little_endian_single8, little_endian_single8.
  rewrite little_endian_cons8, little_endian_single8.
  rewrite !Z_to_bv_bv_unsigned.
  apply bv_eq.
  rewrite bv_concat_unsigned by reflexivity.
  rewrite lor_shift_add.
  rewrite Z_to_bv_small.
  - change (2 ^ Z.of_N 8) with 256. ring.
  - change (bv_modulus 16) with 65536.
    pose proof (bv_unsigned_in_range 8 b0) as Hb0.
    pose proof (bv_unsigned_in_range 8 b1) as Hb1.
    change (bv_modulus 8) with 256 in Hb0, Hb1.
    nia.
Qed.

Lemma sail_plain_ram_payload_two_w1 ram pa :
  autocast
    (@update_subrange_vec_dec 16
      (@update_subrange_vec_dec 16 (Sail.zeros' 16) 7 0
        (autocast (sail_plain_ram_payload ram pa W1)))
      15 8 (autocast (sail_plain_ram_payload ram (advance pa 1) W1)))
  = sail_plain_ram_payload ram pa W2.
Proof.
  rewrite !autocast_refl.
  rewrite two_slice_updates_pack.
  unfold sail_plain_ram_payload.
  cbn [width_bytes_Z width_bytes].
  apply payload_two_bytes.
Qed.

(* Odd W2 specialization: the split decision is discharged from the odd
   address, and the two one-byte RAM reads are constructed from the bus
   range facts instead of being assumed. *)
Corollary sail_checked_mem_read_w2_odd_from_checks base size
    (pbmt : ST.page_based_mem_type) (priv : ST.Privilege) (pa : paddr)
    (s : ST.regstate) (ram : RamState) (info : ST.Phys_Mem_Access_Info)
    tpma tp0 tm0 tp1 tm1 :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  ST.Phys_Mem_Access_Info_granule_size_exp info = 0 ->
  ST.Phys_Mem_Access_Info_splittable info = ST.CanSplit ->
  range_contains base size pa W1 = true ->
  range_contains base size (advance pa 1) W1 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.check_pma_with_pmp_priority (sail_plain_ram_access PlainData)
      pbmt priv (ST.Physaddr pa) 2 false)
    (s, ram) (Values.Ok info) (s, ram) tpma ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 1 (sail_plain_ram_access PlainData) priv)
    (s, ram) None (s, ram) tp0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr pa) 1)
    (s, ram) false (s, ram) tm0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr (advance pa 1)) 1
      (sail_plain_ram_access PlainData) priv)
    (s, ram) None (s, ram) tp1 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr (advance pa 1)) 1)
    (s, ram) false (s, ram) tm1 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.checked_mem_read (sail_plain_ram_access PlainData)
        pbmt priv (ST.Physaddr pa) 2 false false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W2, tt))
      (s, ram) tr.
Proof.
  intros Hodd Hgran Hspl Hrange0 Hrange1 Hpma Hpmp0 Hmmio0 Hpmp1 Hmmio1.
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 2
      (ST.Phys_Mem_Access_Info_granule_size_exp info)
      (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (2, 1)).
  { rewrite Hgran, Hspl. now apply mem_misaligned_split_misaligned_w2_odd. }
  pose proof (sail_read_plain_ram_exact base size PlainData pa W1 s ram Hrange0)
    as Hread0.
  pose proof (sail_read_plain_ram_exact base size PlainData (advance pa 1) W1
    s ram Hrange1) as Hread1.
  destruct (sail_checked_mem_read_w2_misaligned_from_checks base size PlainData
    pbmt priv pa s ram info tpma tp0 tm0
    [sail_plain_ram_event PlainData ram pa W1] tp1 tm1
    [sail_plain_ram_event PlainData ram (advance pa 1) W1]
    Hpma Hsplit Hpmp0 Hmmio0 Hread0 Hpmp1 Hmmio1 Hread1) as (tr & Hrun).
  exists tr. now rewrite sail_plain_ram_payload_two_w1 in Hrun.
Qed.

(* Macro form: the full generated read loop returns the Sail W2 payload, the
   Hart side splits the same access into two one-byte chunks, and the two
   projected Sail read events reproduce exactly Hart's byte-addressed RAM
   contents. *)
Theorem mem_misaligned_w2_checked_read_macro base size
    (pbmt : ST.page_based_mem_type) (priv : ST.Privilege) (pa : paddr)
    (s : ST.regstate) (ram : RamState) (info : ST.Phys_Mem_Access_Info)
    tpma tp0 tm0 tp1 tm1 :
  Z.rem (bv_unsigned pa) 2 = 1 ->
  ST.Phys_Mem_Access_Info_granule_size_exp info = 0 ->
  ST.Phys_Mem_Access_Info_splittable info = ST.CanSplit ->
  range_contains base size pa W1 = true ->
  range_contains base size (advance pa 1) W1 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.check_pma_with_pmp_priority (sail_plain_ram_access PlainData)
      pbmt priv (ST.Physaddr pa) 2 false)
    (s, ram) (Values.Ok info) (s, ram) tpma ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 1 (sail_plain_ram_access PlainData) priv)
    (s, ram) None (s, ram) tp0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr pa) 1)
    (s, ram) false (s, ram) tm0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr (advance pa 1)) 1
      (sail_plain_ram_access PlainData) priv)
    (s, ram) None (s, ram) tp1 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.within_mmio_readable (ST.Physaddr (advance pa 1)) 1)
    (s, ram) false (s, ram) tm1 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.checked_mem_read (sail_plain_ram_access PlainData)
        pbmt priv (ST.Physaddr pa) 2 false false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W2, tt))
      (s, ram) tr /\
    split_access_chunks pa W2 = [(pa, W1); (advance pa 1, W1)] /\
    flat_map data_read_bytes
      (ram_reads base size
        [sail_plain_ram_event PlainData ram pa W1;
         sail_plain_ram_event PlainData ram (advance pa 1) W1])
      = addressed_bytes pa (mem_read_bytes ram pa 2).
Proof.
  intros Hodd Hgran Hspl Hrange0 Hrange1 Hpma Hpmp0 Hmmio0 Hpmp1 Hmmio1.
  destruct (sail_checked_mem_read_w2_odd_from_checks base size pbmt priv pa s ram
    info tpma tp0 tm0 tp1 tm1 Hodd Hgran Hspl Hrange0 Hrange1
    Hpma Hpmp0 Hmmio0 Hpmp1 Hmmio1) as (tr & Hrun).
  exists tr. repeat split; [exact Hrun| |].
  - now apply mem_misaligned_chunks_w2_odd.
  - now apply mem_misaligned_sail_two_w1_bytes.
Qed.
