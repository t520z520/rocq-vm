(** * Agreement of the generated Sail scalar splitters with the source plans *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR PMP Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessGeometry.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_virtual_ranges_agree (va : vaddr) (paged : bool) (w : AccessWidth) :
  exists first second,
    @Sail.split_on_page_boundary 64 va (width_bytes_Z w) = ST.returnM (first, second) /\
    scalar_virtual_ranges paged va w =
      if paged && (0 <? second) then
        [(va, Z.to_nat first); (@add_vec_int 64 va first, Z.to_nat second)]
      else [(va, width_bytes w)].
Proof.
  pose (n := width_bytes_Z w).
  pose (room := 4096 - bv_unsigned va mod 4096).
  assert (Hn : 1 <= n <= 8) by (destruct w; cbv [n width_bytes_Z width_bytes]; lia).
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hr.
  assert (Hroom : 1 <= room) by (unfold room; lia).
  exists (Z.min n room), (n - Z.min n room).
  split; [now apply sail_scalar_page_split|].
  unfold scalar_virtual_ranges.
  change ((if paged && (room <? n) then
      [(va, Z.to_nat room); (bv_add_Z va room, width_bytes w - Z.to_nat room)%nat]
    else [(va, width_bytes w)]) =
    (if paged && (0 <? n - Z.min n room) then
      [(va, Z.to_nat (Z.min n room));
       (@add_vec_int 64 va (Z.min n room), Z.to_nat (n - Z.min n room))]
    else [(va, width_bytes w)])).
  destruct (room <? n) eqn:Hsplit.
  - apply Z.ltb_lt in Hsplit. rewrite Z.min_r by lia.
    replace (0 <? n - room) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z2Nat.inj_sub by lia.
    unfold n, width_bytes_Z. rewrite Nat2Z.id, sail_scalar_address_offset. reflexivity.
  - apply Z.ltb_ge in Hsplit. rewrite Z.min_l by lia.
    replace (n - n) with 0 by lia. now destruct paged.
Qed.

Theorem sail_scalar_native_width_agrees (pa : paddr) (len : nat) :
  (1 <= len <= 8)%nat ->
  scalar_aligned_odd_range pa len = false ->
  let width := scalar_uniform_width pa len in
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
    ST.returnM (Z.of_nat (len / width_bytes width), width_bytes_Z width).
Proof.
  intros Hlen Hnative width.
  rewrite sail_scalar_uniform_split by lia.
  rewrite Nat2Z.inj_div. unfold width_bytes_Z.
  assert (Hwidth :
    sail_scalar_uniform_width (bv_unsigned pa) (Z.of_nat len) =
      Z.of_nat (width_bytes width)).
  { unfold width, scalar_uniform_width, sail_scalar_uniform_width.
    unfold scalar_aligned_odd_range in Hnative.
    destruct (bv_unsigned pa mod Z.of_nat len =? 0) eqn:Halign.
    - cbn [andb] in Hnative.
      assert (Hcases : len = 1%nat \/ len = 2%nat \/ len = 3%nat \/ len = 4%nat \/
        len = 5%nat \/ len = 6%nat \/ len = 7%nat \/ len = 8%nat) by lia.
      destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
        cbn [Z.of_nat Pos.of_succ_nat] in Halign, Hnative;
        try discriminate Hnative; try reflexivity;
        rewrite ?Halign;
        try reflexivity.
      all: match type of Halign with
           | (?a mod ?n =? 0) = true =>
               let nz := eval vm_compute in n in
               change ((a mod nz =? 0) = true) in Halign
           end.
      all: destruct (ScalarAccessGeometry.scalar_mod8_low_bits (bv_unsigned pa)) as [H4 H2];
        rewrite <- ?H4, <- ?H2 in *;
        pose proof (Z.mod_pos_bound (bv_unsigned pa) 8 ltac:(lia)) as Hr;
        remember (bv_unsigned pa mod 8) as low;
        assert (Hl : low = 0 \/ low = 1 \/ low = 2 \/ low = 3 \/
          low = 4 \/ low = 5 \/ low = 6 \/ low = 7) by lia;
        destruct Hl as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
        try discriminate Halign; reflexivity.
    - unfold ScalarAccessGeometry.scalar_largest_common_pow2.
      destruct ((bv_unsigned pa mod 8 =? 0) && (Z.of_nat len mod 8 =? 0))%bool;
      [reflexivity|].
      destruct ((bv_unsigned pa mod 4 =? 0) && (Z.of_nat len mod 4 =? 0))%bool;
      [reflexivity|].
      now destruct ((bv_unsigned pa mod 2 =? 0) && (Z.of_nat len mod 2 =? 0))%bool. }
  now rewrite Hwidth.
Qed.

Lemma scalar_uniform_width_covers (pa : paddr) (len : nat) :
  let n := width_bytes (scalar_uniform_width pa len) in
  ((len / n) * n = len)%nat.
Proof.
  cbv zeta.
  assert (Hexact : forall n : nat, n <> 0%nat ->
    Z.of_nat len mod Z.of_nat n = 0 ->
    ((len / n) * n = len)%nat).
  { intros n Hn Hrem.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mul, Nat2Z.inj_div.
    symmetry. rewrite Z.mul_comm.
    apply Z.div_exact; lia. }
  unfold scalar_uniform_width.
  destruct ((bv_unsigned pa mod 8 =? 0) && (Z.of_nat len mod 8 =? 0))%bool eqn:H8.
  { apply Bool.andb_true_iff in H8 as [_ H8].
    apply Hexact; [discriminate|now apply Z.eqb_eq in H8]. }
  destruct ((bv_unsigned pa mod 4 =? 0) && (Z.of_nat len mod 4 =? 0))%bool eqn:H4.
  { apply Bool.andb_true_iff in H4 as [_ H4].
    apply Hexact; [discriminate|now apply Z.eqb_eq in H4]. }
  destruct ((bv_unsigned pa mod 2 =? 0) && (Z.of_nat len mod 2 =? 0))%bool eqn:H2.
  { apply Bool.andb_true_iff in H2 as [_ H2].
    apply Hexact; [discriminate|now apply Z.eqb_eq in H2]. }
  apply Hexact; [discriminate|apply Z.mod_1_r].
Qed.

(** Native physical widths have identical ordered access addresses and widths.
    The RocqVM list records the PMP decision at each generated access address. *)
Theorem sail_scalar_native_plan_agrees (cs : CsrState) (eff : PrivilegeMode)
    (acc : AccessType) (pa : paddr) (len : nat) (attrs : PMAAttributes) :
  (1 <= len <= 8)%nat ->
  scalar_aligned_odd_range pa len = false ->
  let width := scalar_uniform_width pa len in
  exists count,
    Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
      ST.returnM (count, width_bytes_Z width) /\
    scalar_physical_checks cs eff acc pa len attrs =
      map (fun i =>
        let addr := @add_vec_int 64 pa (Z.of_nat i * width_bytes_Z width) in
        (addr, width, pmp_check (csr_pmp cs) eff addr width acc))
      (seq 0 (Z.to_nat count)).
Proof.
  intros Hlen Hnative width.
  exists (Z.of_nat (len / width_bytes width)).
  split; [now apply sail_scalar_native_width_agrees|].
  unfold scalar_physical_checks. rewrite Hnative, Nat2Z.id.
  apply map_ext. intro i. rewrite sail_scalar_address_offset, Nat2Z.inj_mul.
  reflexivity.
Qed.

(** For aligned nonstandard RAM sizes, Sail uses one physical access and
    RocqVM covers its bytes with a sequence of native accesses sharing one
    whole-range PMP decision. *)
Theorem sail_scalar_nonstandard_ram_plan (cs : CsrState) (eff : PrivilegeMode)
    (acc : AccessType) (pa : paddr) (len : nat) (attrs : PMAAttributes) :
  (1 <= len <= 8)%nat ->
  scalar_aligned_odd_range pa len = true ->
  pma_mem_type attrs = MainMemory ->
  let width := scalar_uniform_width pa len in
  let count := (len / width_bytes width)%nat in
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
    ST.returnM (1, Z.of_nat len) /\
  (count * width_bytes width = len)%nat /\
  scalar_physical_checks cs eff acc pa len attrs =
    map (fun i =>
      (@add_vec_int 64 pa (Z.of_nat i * width_bytes_Z width), width,
       pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len) acc all_pmp_indices))
    (seq 0 count).
Proof.
  intros Hlen Hodd Hram width count.
  split.
  - rewrite sail_scalar_uniform_split by lia.
    unfold scalar_aligned_odd_range in Hodd.
    apply Bool.andb_true_iff in Hodd as [Halign _].
    unfold sail_scalar_uniform_width. rewrite Halign, Z.div_same by lia.
    reflexivity.
  - split; [apply scalar_uniform_width_covers|].
    unfold scalar_physical_checks. rewrite Hodd, Hram.
    apply map_ext. intro i. rewrite sail_scalar_address_offset, Nat2Z.inj_mul.
    reflexivity.
Qed.
