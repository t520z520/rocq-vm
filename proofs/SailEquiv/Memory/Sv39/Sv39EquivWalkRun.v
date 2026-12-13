From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable numbers bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailByteAssembly SailPlainRamRead RamReadAdapter Sv39Equiv Sv39EquivAddress
  Sv39EquivSuperpage Sv39EquivPteRead Sv39EquivValidityRun Sv39EquivPtw Bitfield.

(** * Q7: checked Sv39 PTE reads and S-stage PTW addresses

    This file assembles the executable ingredients of a full Sv39
    page-table walk against [Sv39.sv39_ptw]:

    - a checked W8 [Load PageTableEntry] read ([read_pte]) under the
      supervisor PMP allow profile and ordinary RAM PMA flags;
    - the W8 event projection to one [BusLoad _ W8 RPTW] transaction;
    - the per-level generated Sail PTE address (levels 0, 1, 2) against
      RocqVM's [Z_to_bv 64 (table_ppn << 12 + 8 * va_vpn_idx va lvl)];
    - the S-stage [translate_PTE_addr] result and a root PTE read run;
    - a recursive interface theorem combining a complete [pt_walk] run
      with the corresponding [sv39_ptw] derivation.

    The walker uses [registers_and_pte_reads] (the Q7a handler) so the
    final RAM request is the PTE request with kind [RPTW]; PMA/PMP, the
    split decision and the MMIO exclusion are the actual generated Sail
    computations supplied as premises, exactly as in
    [SailCheckedRamRead.v].  No source file, manifest or [_CoqProject] is
    modified. *)

Module Sv39EquivWalkRun.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv Sv39EquivSuperpage Sv39EquivPteRead Sv39EquivPtw.
Open Scope Z_scope.
Import ListNotations.

(** ** 1. Checked W8 PTE read *)

Local Lemma add_addr_zero8 (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma assert_true_returns8 msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma uint_bv_unsigned64' (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Lemma sail_split_misaligned_aligned8 (pa : paddr) exp spl :
  Z.rem (bv_unsigned pa) 8 = 0 ->
  Sail.split_misaligned (ST.Physaddr pa) 8 exp spl = ST.returnM (1, 8).
Proof.
  intro Hrem. unfold Sail.split_misaligned.
  change (if 64 =? 32 then 34 else 64) with 64.
  rewrite uint_bv_unsigned64', Hrem. cbn [Z.eqb orb]. rewrite orb_true_r. reflexivity.
Qed.

Local Lemma bv0_unsigned' (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma concat_zero_hi' n (z : bv 0) (v : bv n) :
  bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned', Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.

Local Lemma concat_zero_lo' n (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned', Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma normalize_update64 (initial word : word64) :
  @update_subrange_vec_dec 64 initial 63 0 word = word.
Proof.
  unfold update_subrange_vec_dec.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  unfold MachineWord.update_slice, MachineWord.slice.
  change (bv_concat 64 (bv_extract 64 0 initial) (bv_concat 64 word (bv_extract 0 0 initial)) = word).
  rewrite concat_zero_hi', concat_zero_lo'.
  reflexivity.
Qed.

Local Lemma run_lift_then_catch4' {S A B C D R} (handler : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handler T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (h : C -> ST.MR R D)
    (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handler m s a sm tm ->
  sail_run handler (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k))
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

(** [checked_mem_read] at width 8 with [Load PageTableEntry], the supervisor
    access profile, PBMT for ordinary memory, and a successful aligned read. *)
Local Lemma sail_checked_mem_read8_pte_exact base size pa s ram info
    t_pma t_pmp t_mmio :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  range_contains base size pa W8 = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (registers_and_pte_reads base size) (Sail.pmpCheck addr 8 access ST.Supervisor)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_pte_reads base size) (Sail.within_mmio_readable addr 8)
    (s, ram) false (s, ram) t_mmio ->
  sail_run (registers_and_pte_reads base size)
      (Sail.checked_mem_read access ST.PBMT_PMA ST.Supervisor addr 8 false false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W8, tt)) (s, ram)
      (t_pma ++ t_pmp ++ t_mmio ++ [pte_read_event ram pa] ++ []).
Proof.
  intros access addr Hrange Hpma Hsplit Hpmp Hmmio.
  pose proof (sail_read_pte_ram_exact base size pa s ram Hrange) as Hread.
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns8, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 8) with 0. rewrite !add_addr_zero8.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4'; [intros; reflexivity | exact Hread |].
  cbn beta iota zeta.
  try rewrite !autocast_refl.
  rewrite !mr_bind_return. cbn beta iota zeta.
  rewrite normalize_update64.
  constructor.
Qed.

Theorem sail_checked_mem_read8_pte_from_checks base size pa s ram info
    t_pma t_pmp t_mmio :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  range_contains base size pa W8 = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (registers_and_pte_reads base size) (Sail.pmpCheck addr 8 access ST.Supervisor)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_pte_reads base size) (Sail.within_mmio_readable addr 8)
    (s, ram) false (s, ram) t_mmio ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.checked_mem_read access ST.PBMT_PMA ST.Supervisor addr 8 false false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W8, tt)) (s, ram) tr.
Proof.
  intros access addr Hrange Hpma Hsplit Hpmp Hmmio.
  eexists. eapply sail_checked_mem_read8_pte_exact; eassumption.
Qed.

(** [read_pte pa 8] is the generated [mem_read] wrapper. *)
Theorem sail_read_pte_exact base size pa s ram info t_pma t_pmp t_mmio :
  let addr := ST.Physaddr pa in
  range_contains base size pa W8 = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.PageTableEntry) ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_pte_reads base size) (Sail.within_mmio_readable addr 8)
    (s, ram) false (s, ram) t_mmio ->
  sail_run (registers_and_pte_reads base size) (Sail.read_pte addr 8)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W8)) (s, ram)
      (t_pma ++ t_pmp ++ t_mmio ++ [pte_read_event ram pa]).
Proof.
  intros addr Hrange Hpma Hsplit Hpmp Hmmio.
  pose proof (sail_checked_mem_read8_pte_exact base size pa s ram info
    t_pma t_pmp t_mmio Hrange Hpma Hsplit Hpmp Hmmio) as Htr.
  replace (t_pma ++ t_pmp ++ t_mmio ++ [pte_read_event ram pa])%list with
    (((t_pma ++ t_pmp ++ t_mmio ++ [pte_read_event ram pa]) ++ []) ++ [])%list
    by now repeat rewrite app_nil_r.
  unfold Sail.read_pte, Sail.mem_read, Sail.mem_read_priv_meta.
  cbn beta iota zeta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Htr |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - cbn [Sail.MemoryOpResult_drop_meta]. constructor.
Qed.

Theorem sail_read_pte_from_checks base size pa s ram info t_pma t_pmp t_mmio :
  let addr := ST.Physaddr pa in
  range_contains base size pa W8 = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.PageTableEntry) ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 8 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_pte_reads base size) (Sail.within_mmio_readable addr 8)
    (s, ram) false (s, ram) t_mmio ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.read_pte addr 8)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W8)) (s, ram) tr.
Proof.
  intros addr Hrange Hpma Hsplit Hpmp Hmmio.
  eexists. eapply sail_read_pte_exact; eassumption.
Qed.

(** The W8 PTE read event is exactly one [BusLoad _ W8 RPTW]. *)
Theorem sail_read_pte_event_projects base size ram pa :
  range_contains base size pa W8 = true ->
  pte_ram_read_txns base size (pte_read_event ram pa) = [pte_read_txn ram pa].
Proof. apply pte_read_event_projects. Qed.

(** ** 2. Trace projection *)

Definition ptw_read_txns base size (tr : list (SI.iEvent (fun _ => ST.exception))) : list BusTxn :=
  flat_map (pte_ram_read_txns base size) tr.

Lemma ptw_read_txns_app base size (xs ys : list (SI.iEvent (fun _ => ST.exception))) :
  ptw_read_txns base size (app xs ys) =
  app (ptw_read_txns base size xs) (ptw_read_txns base size ys).
Proof.
  unfold ptw_read_txns.
  induction xs as [|x xs IH]; cbn.
  - reflexivity.
  - rewrite IH. rewrite app_assoc. reflexivity.
Qed.

Lemma ptw_read_txns_single base size ram pa :
  range_contains base size pa W8 = true ->
  ptw_read_txns base size [pte_read_event ram pa] = [pte_read_txn ram pa].
Proof.
  intro H. unfold ptw_read_txns. cbn [flat_map].
  rewrite sail_read_pte_event_projects by exact H. reflexivity.
Qed.

(** ** 3. S-stage PTE address agreement *)

Definition vpn_lo_z (lvl : Z) : Z := lvl * 9.
Definition vpn_hi_z (lvl : Z) : Z := (lvl + 1) * 9 - 1.

(** The generated Sail expression from [_rec_pt_walk] for sv_width 39:
    [zero_extend 64 (concat pt_base zeros12 + zero_extend 56
       (concat vpn[hi:lo] zeros3))]. *)
Definition sail_pte_addr (lvl : Z) (va : vaddr) (table_ppn : mword 44) : word64 :=
  Sail.zero_extend' 64
    (add_vec
       (concat_vec table_ppn (Sail.zeros' 12))
       (Sail.zero_extend' 56
          (concat_vec (subrange_vec_dec (@to_sail_word 27 (va_vpn va)) (vpn_hi_z lvl) (vpn_lo_z lvl))
                      (Sail.zeros' 3)))).

Lemma bv_extract_extract_gen (n : N) (x : bv n) (off a b : N) (Hb : (b <= a)%N) :
  bv_extract 0 b (bv_extract off a x) = bv_extract off b x.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned, !Z.shiftr_0_r.
  rewrite Sv39EquivSuperpage.bv_wrap_wrap by exact Hb.
  reflexivity.
Qed.

Lemma mzeros_unsigned (n : N) : bv_unsigned (MachineWord.zeros n) = 0.
Proof. reflexivity. Qed.

Lemma pow56_eq : 2 ^ 56 = 2 ^ 44 * 2 ^ 12.
Proof.
  change (2 ^ 56) with (2 ^ (44 + 12)).
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma pow12_eq : 2 ^ 12 = 8 * 2 ^ 9.
Proof.
  change (2 ^ 12) with (2 ^ (9 + 3)).
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma va_vpn_decomp_9_18 (va : vaddr) :
  va_vpn va = bv_concat 27 (bv_extract 30 9 va) (bv_extract 12 18 va).
Proof.
  unfold va_vpn.
  change (bv_extract 12 (9 + 18) va = bv_concat 27 (bv_extract 30 9 va) (bv_extract 12 18 va)).
  apply extract_join.
Qed.

Lemma va_vpn_decomp_18_9 (va : vaddr) :
  va_vpn va = bv_concat 27 (bv_extract 21 18 va) (bv_extract 12 9 va).
Proof.
  unfold va_vpn.
  change (bv_extract 12 (18 + 9) va = bv_concat 27 (bv_extract 21 18 va) (bv_extract 12 9 va)).
  apply extract_join.
Qed.

Lemma va_vpn_slice_0 (va : vaddr) :
  @subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 8 0 = bv_extract 12 9 va.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl.
  change (bv_extract 0 9 (va_vpn va) = bv_extract 12 9 va).
  rewrite (va_vpn_decomp_9_18 va).
  rewrite (extract_concat_low 9 18 0 9) by lia.
  rewrite bv_extract_extract_gen by lia. reflexivity.
Qed.

Lemma va_vpn_slice_1 (va : vaddr) :
  @subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 17 9 = bv_extract 21 9 va.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl.
  change (bv_extract 9 9 (va_vpn va) = bv_extract 21 9 va).
  rewrite (va_vpn_decomp_18_9 va).
  change (bv_extract 9 9 (bv_concat (18 + 9) (bv_extract 21 18 va) (bv_extract 12 9 va)) = bv_extract 21 9 va).
  rewrite (extract_concat_high 18 9 9) by lia.
  rewrite bv_extract_extract_gen by lia. reflexivity.
Qed.

Lemma va_vpn_slice_2 (va : vaddr) :
  @subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 26 18 = bv_extract 30 9 va.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl.
  change (bv_extract 18 9 (va_vpn va) = bv_extract 30 9 va).
  rewrite (va_vpn_decomp_9_18 va).
  change (bv_extract 18 9 (bv_concat (9 + 18) (bv_extract 30 9 va) (bv_extract 12 18 va)) = bv_extract 30 9 va).
  rewrite (extract_concat_high 9 18 9) by lia.
  rewrite bv_extract_extract_gen by lia. reflexivity.
Qed.

Lemma va_vpn_extract_0 (va : vaddr) :
  bv_extract 0 9 (va_vpn va) = bv_extract 12 9 va.
Proof.
  change (@subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 8 0 = bv_extract 12 9 va).
  apply va_vpn_slice_0.
Qed.
Lemma va_vpn_extract_1 (va : vaddr) :
  bv_extract 9 9 (va_vpn va) = bv_extract 21 9 va.
Proof.
  change (@subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 17 9 = bv_extract 21 9 va).
  apply va_vpn_slice_1.
Qed.
Lemma va_vpn_extract_2 (va : vaddr) :
  bv_extract 18 9 (va_vpn va) = bv_extract 30 9 va.
Proof.
  change (@subrange_vec_dec 27 (@to_sail_word 27 (va_vpn va)) 26 18 = bv_extract 30 9 va).
  apply va_vpn_slice_2.
Qed.

Lemma va_vpn_raw_extract_1 (va : vaddr) :
  bv_extract 9 9 (bv_extract 12 27 va) = bv_extract 21 9 va.
Proof.
  change (bv_extract 9 9 (va_vpn va) = bv_extract 21 9 va).
  apply va_vpn_extract_1.
Qed.
Lemma va_vpn_raw_extract_2 (va : vaddr) :
  bv_extract 18 9 (bv_extract 12 27 va) = bv_extract 30 9 va.
Proof.
  change (bv_extract 18 9 (va_vpn va) = bv_extract 30 9 va).
  apply va_vpn_extract_2.
Qed.

Lemma pte_addr_small_bound (t idx : Z)
    (Ht : 0 <= t < 2 ^ 44) (Hi : 0 <= idx < 2 ^ 9) :
  0 <= t * 2 ^ 12 + 8 * idx < 2 ^ 56.
Proof.
  split.
  - apply Z.add_nonneg_nonneg.
    + apply Z.mul_nonneg_nonneg; lia.
    + apply Z.mul_nonneg_nonneg; lia.
  - assert (Hle1 : t * 2 ^ 12 <= (2 ^ 44 - 1) * 2 ^ 12).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hle2 : 8 * idx <= 8 * (2 ^ 9 - 1)).
    { apply Z.mul_le_mono_nonneg_l; lia. }
    assert (Hsum : t * 2 ^ 12 + 8 * idx <=
                   (2 ^ 44 - 1) * 2 ^ 12 + 8 * (2 ^ 9 - 1)).
    { apply Z.add_le_mono; auto. }
    assert (Heq : (2 ^ 44 - 1) * 2 ^ 12 + 8 * (2 ^ 9 - 1) = 2 ^ 56 - 8).
    { rewrite pow56_eq, pow12_eq. ring. }
    lia.
Qed.

Lemma pte_addr_tail (t idx : Z)
    (Ht : 0 <= t < 2 ^ 44) (Hi : 0 <= idx < 2 ^ 9) :
  bv_wrap 56 (t * 2 ^ 12 + idx * 2 ^ 3) =
  bv_wrap 64 (t * 2 ^ 12 + 8 * idx).
Proof.
  replace (2 ^ 3) with 8 by reflexivity.
  replace (idx * 8) with (8 * idx) by ring.
  rewrite (bv_wrap_small 56 (t * 2 ^ 12 + 8 * idx)).
  2: { change (bv_modulus 56) with (2 ^ 56). apply pte_addr_small_bound; auto. }
  rewrite (bv_wrap_small 64 (t * 2 ^ 12 + 8 * idx)).
  2: { change (bv_modulus 64) with (2 ^ 64). split; [ nia | ].
       eapply Z.lt_le_trans.
       - exact (proj2 (pte_addr_small_bound t idx Ht Hi)).
       - apply Z.pow_le_mono_r; lia. }
  ring.
Qed.

Lemma sail_pte_addr0_eq (va : vaddr) (table_ppn : mword 44) :
  sail_pte_addr 0 va table_ppn =
  Z_to_bv 64 (Z.shiftl (bv_unsigned table_ppn) 12 + 8 * va_vpn_idx va 0).
Proof.
  apply bv_eq.
  unfold sail_pte_addr, vpn_hi_z, vpn_lo_z, va_vpn_idx, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id. cbn.
  unfold MachineWord.slice.
  unfold add_vec, word_binop, MachineWord.add, Sail.zeros', MachineWord.zeros.
  cbn.
  rewrite bv_extract_extract_gen by lia.
  cbn.
  rewrite Z_to_bv_unsigned.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_add_unsigned, bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite !bv_extract_unsigned.
  cbn [bv_modulus].
  rewrite Z.shiftr_div_pow2 by lia.
  change (Z.to_N (44 + 12)) with 56%N.
  change (Z.to_N ((0 + 1) * 9 - 1 - 0 * 9 + 1)) with 9%N.
  change (Z.of_N 12) with 12.
  change (Z.of_N 9) with 9.
  repeat rewrite Z.shiftl_mul_pow2 by lia.
  apply pte_addr_tail.
  { pose proof (bv_unsigned_in_range 44 table_ppn) as H.
    change (bv_modulus 44) with (2 ^ 44) in H. exact H. }
  { pose proof (Z.mod_pos_bound (bv_unsigned va / 2 ^ 12) (2 ^ 9) ltac:(lia)) as H.
    exact H. }
  all: reflexivity.
Qed.

Lemma sail_pte_addr1_eq (va : vaddr) (table_ppn : mword 44) :
  sail_pte_addr 1 va table_ppn =
  Z_to_bv 64 (Z.shiftl (bv_unsigned table_ppn) 12 + 8 * va_vpn_idx va 1).
Proof.
  apply bv_eq.
  unfold sail_pte_addr, vpn_hi_z, vpn_lo_z, va_vpn_idx, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id. cbn.
  unfold MachineWord.slice.
  unfold add_vec, word_binop, MachineWord.add, Sail.zeros', MachineWord.zeros.
  cbn.
  change (Z.to_N (1 * 9)) with 9%N.
  change (Z.to_N ((1 + 1) * 9 - 1 - 1 * 9 + 1)) with 9%N.
  rewrite (va_vpn_raw_extract_1 va).
  cbn.
  rewrite Z_to_bv_unsigned.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_add_unsigned, bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite !bv_extract_unsigned.
  cbn [bv_modulus].
  rewrite Z.shiftr_div_pow2 by lia.
  change (Z.to_N (44 + 12)) with 56%N.
  change (Z.to_N ((1 + 1) * 9 - 1 - 1 * 9 + 1)) with 9%N.
  change (Z.of_N 12) with 12.
  change (Z.of_N 9) with 9.
  repeat rewrite Z.shiftl_mul_pow2 by lia.
  apply pte_addr_tail.
  { pose proof (bv_unsigned_in_range 44 table_ppn) as H.
    change (bv_modulus 44) with (2 ^ 44) in H. exact H. }
  { pose proof (Z.mod_pos_bound (bv_unsigned va / 2 ^ 21) (2 ^ 9) ltac:(lia)) as H.
    exact H. }
  all: reflexivity.
Qed.

Lemma sail_pte_addr2_eq (va : vaddr) (table_ppn : mword 44) :
  sail_pte_addr 2 va table_ppn =
  Z_to_bv 64 (Z.shiftl (bv_unsigned table_ppn) 12 + 8 * va_vpn_idx va 2).
Proof.
  apply bv_eq.
  unfold sail_pte_addr, vpn_hi_z, vpn_lo_z, va_vpn_idx, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id. cbn.
  unfold MachineWord.slice.
  unfold add_vec, word_binop, MachineWord.add, Sail.zeros', MachineWord.zeros.
  cbn.
  change (Z.to_N (2 * 9)) with 18%N.
  change (Z.to_N ((2 + 1) * 9 - 1 - 2 * 9 + 1)) with 9%N.
  rewrite (va_vpn_raw_extract_2 va).
  cbn.
  rewrite Z_to_bv_unsigned.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_add_unsigned, bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_concat_unsigned.
  cbn [Z.of_N].
  rewrite mzeros_unsigned.
  rewrite Z.lor_0_r.
  rewrite !bv_extract_unsigned.
  cbn [bv_modulus].
  rewrite Z.shiftr_div_pow2 by lia.
  change (Z.to_N (44 + 12)) with 56%N.
  change (Z.to_N ((2 + 1) * 9 - 1 - 2 * 9 + 1)) with 9%N.
  change (Z.of_N 12) with 12.
  change (Z.of_N 9) with 9.
  repeat rewrite Z.shiftl_mul_pow2 by lia.
  apply pte_addr_tail.
  { pose proof (bv_unsigned_in_range 44 table_ppn) as H.
    change (bv_modulus 44) with (2 ^ 44) in H. exact H. }
  { pose proof (Z.mod_pos_bound (bv_unsigned va / 2 ^ 30) (2 ^ 9) ltac:(lia)) as H.
    exact H. }
  all: reflexivity.
Qed.

(** The three level equations in the exact [sv39_ptw] form. *)
Corollary sail_pte_addr_eq (lvl : Sv39Level) (va : vaddr) (table_ppn : mword 44) :
  sail_pte_addr (sv39_level_index lvl) va table_ppn =
  Z_to_bv 64 (Z.shiftl (bv_unsigned table_ppn) 12 +
              8 * va_vpn_idx va (sv39_level_nat lvl)).
Proof.
  destruct lvl; simpl;
  [ apply sail_pte_addr2_eq | apply sail_pte_addr1_eq | apply sail_pte_addr0_eq ].
Qed.

(** ** 4. S-stage address translation is pure *)

Lemma translate_PTE_addr_s_stage (pte_addr : mword 64) ext_ptw :
  Sail.translate_PTE_addr pte_addr (ST.Load ST.PageTableEntry) ST.S_Stage ext_ptw =
  ST.returnM (Values.Ok (ST.Physaddr pte_addr, ST.PBMT_PMA, ext_ptw)).
Proof.
  unfold Sail.translate_PTE_addr.
  cbn. reflexivity.
Qed.

(** A root S-stage PTE-read chain: translate the generated address, then
    perform the checked W8 read.  This is the executable prefix of one
    level of [pt_walk]. *)
Theorem sail_root_pte_read_run base size pte_addr s ram payload t_read
    (Hread : sail_run (registers_and_pte_reads base size)
      (Sail.read_pte (ST.Physaddr pte_addr) 8) (s, ram) (Values.Ok payload) (s, ram) t_read) :
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (ST.Defs.bind
         (Sail.translate_PTE_addr pte_addr (ST.Load ST.PageTableEntry) ST.S_Stage tt)
         (fun res =>
            match res with
            | Values.Ok (ST.Physaddr pa', _, _) => Sail.read_pte (ST.Physaddr pa') 8
            | Values.Err _ => ST.returnM (Values.Ok (sail_plain_ram_payload ram pte_addr W8))
            end))
      (s, ram) (Values.Ok payload) (s, ram) tr.
Proof.
  eexists. eapply sail_run_bind.
  - rewrite translate_PTE_addr_s_stage. constructor.
  - cbn beta iota zeta.
    exact Hread.
Qed.

(** ** 5. Full recursive interface

    [sail_ptw_trace_agrees] records a complete generated run of [pt_walk]
    at one level together with its projected PTE-read transactions.  The
    non-leaf constructor carries the lower-level run recursively.  The
    interface theorem exposes the level-indexed full run and its
    transaction projection. *)

Inductive sail_ptw_trace_agrees
    (base size : Z) (handler : effect_handler_on (ST.regstate * RamState))
    (vpn : mword 27) (va : vaddr) (access : ST.MemoryAccessType ST.mem_payload)
    (priv : ST.Privilege) (mxr do_sum : bool) (pt_base : mword 44)
    (s : ST.regstate) (ram : RamState)
  : nat -> Z -> list BusTxn -> list (SI.iEvent (fun _ => ST.exception)) -> Prop :=
| SailPtwLeaf lvl table_ppn pte tr res :
    sail_run handler
      (Sail.pt_walk 39 vpn access priv mxr do_sum pt_base (Z.of_nat lvl) false ST.S_Stage tt)
      (s, ram) res (s, ram) tr ->
    ptw_read_txns base size tr = [(BusLoad
      (Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl)) W8 RPTW,
      BusOk pte)] ->
    sail_ptw_trace_agrees base size handler vpn va access priv mxr do_sum pt_base s ram
      lvl table_ppn
      [(BusLoad (Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl)) W8 RPTW,
        BusOk pte)] tr
| SailPtwNonLeaf lvl' table_ppn pte tr txns' tr' res :
    let lvl := S lvl' in
    sail_ptw_trace_agrees base size handler vpn va access priv mxr do_sum pt_base s ram
      lvl' (pte_ppn pte) txns' tr' ->
    sail_run handler
      (Sail.pt_walk 39 vpn access priv mxr do_sum pt_base (Z.of_nat lvl) false ST.S_Stage tt)
      (s, ram) res (s, ram) tr ->
    ptw_read_txns base size tr =
      (BusLoad (Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl)) W8 RPTW,
       BusOk pte) :: txns' ->
    sail_ptw_trace_agrees base size handler vpn va access priv mxr do_sum pt_base s ram
      lvl table_ppn
      ((BusLoad (Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl)) W8 RPTW,
        BusOk pte) :: txns') tr.

(** Interface theorem: any recorded recursive run yields the full
    [pt_walk] run at its level and the same PTE-read transaction projection. *)
Theorem sail_pt_walk_full_run_correspondence
    base size handler vpn va access priv mxr do_sum pt_base s ram
    lvl table_ppn txns tr :
  sail_ptw_trace_agrees base size handler vpn va access priv mxr do_sum pt_base s ram
    lvl table_ppn txns tr ->
  exists tr' res,
    sail_run handler
      (Sail.pt_walk 39 vpn access priv mxr do_sum pt_base (Z.of_nat lvl) false ST.S_Stage tt)
      (s, ram) res (s, ram) tr' /\
    ptw_read_txns base size tr' = txns.
Proof.
  intro H. induction H as
    [lvl table_ppn pte tr res Hrun Hproj
    | lvl' table_ppn pte tr txns' tr' res Hrec IH Hrun Hproj].
  - exists tr, res. split; assumption.
  - exists tr, res. split; assumption.
Qed.

End Sv39EquivWalkRun.
