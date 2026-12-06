(** * Denied source scalar-store chunk as a generated Sail PMP run *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  Sv39EquivPmpScan ScalarAccessPmpScan ScalarAccessSourceGeometry ScalarAccessGeometry
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmpTable
  ScalarAccessWritePmpFault.

Import ListNotations.
Open Scope Z_scope.

Local Lemma nth_error_map_seq_index {A} (f : nat -> A) n i :
  (i < n)%nat -> nth_error (map f (seq 0 n)) i = Some (f i).
Proof.
  intros Hi. rewrite nth_error_map, nth_error_seq.
  destruct (i <? n)%nat eqn:Hlt; [|apply Nat.ltb_ge in Hlt; lia].
  cbn. reflexivity.
Qed.

(** A denied first source chunk fixes the exact Sail fault result at the
    corresponding generated PMP check. The odd aligned widths use the single
    whole-range PMP scan that Sail performs; native plans use the chunk scan. *)
Theorem sail_scalar_ram_pmp_denied_from_source_checks cfg rom cs s ram
    pa len attrs eff (acc : AccessType) fault :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs eff acc pa len attrs) = Some fault ->
  exists more chunk denied,
    (len = S more * chunk)%nat /\
    (1 <= chunk)%nat /\
    Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
      ST.returnM (Z.of_nat (S more), Z.of_nat chunk) /\
    (0 <= denied < Z.of_nat (S more))%Z /\
    fault = @add_vec_int 64 pa (denied * Z.of_nat chunk) /\
    (forall i, 0 <= i < denied ->
      exists trace, sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)))
          (Z.of_nat chunk) (pmp_sail_access acc) (pmp_sail_priv eff))
        (s, mkSailPhysicalMemory rom ram) None
        (s, mkSailPhysicalMemory rom ram) trace) /\
    exists trace, sail_run (sail_scalar_physical_effects cfg)
      (Sail.pmpCheck (ST.Physaddr fault) (Z.of_nat chunk)
        (pmp_sail_access acc) (pmp_sail_priv eff))
      (s, mkSailPhysicalMemory rom ram)
      (Some (pmp_sail_fault acc)) (s, mkSailPhysicalMemory rom ram) trace.
Proof.
  intros Hpmp Hlegal Hlen Hmain Hdenied.
  set (w := scalar_uniform_width pa len).
  set (count := (len / width_bytes w)%nat).
  assert (Hcover : (count * width_bytes w = len)%nat)
    by (unfold count; apply scalar_uniform_width_covers).
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - pose proof (sail_scalar_nonstandard_ram_plan cs eff acc pa len attrs
      Hlen Hodd Hmain) as (Hsplit & _ & Hplan).
    destruct (scalar_first_denied_index _ _ Hdenied)
      as (k & kw & Hnth & Hbefore).
    assert (Hkcount : (k < count)%nat).
    { assert (Hnotnone : nth_error
          (scalar_physical_checks cs eff acc pa len attrs) k <> None)
          by (rewrite Hnth; discriminate).
      pose proof (proj1 (nth_error_Some _ _) Hnotnone) as Hbound.
      rewrite Hplan, length_map, length_seq in Hbound. exact Hbound. }
    unfold count in Hkcount.
    assert (Hfalse : pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa)
      (Z.of_nat len) acc all_pmp_indices = false).
    { rewrite Hplan, nth_error_map_seq_index in Hnth by exact Hkcount.
      pose proof (f_equal (option_map snd) Hnth) as Hdecision.
      now inversion Hdecision. }
    assert (Hk0 : k = 0%nat).
    { destruct k; [reflexivity|].
      pose proof (Hbefore 0%nat (pa, w,
        pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len)
          acc all_pmp_indices)) as Hpre.
      assert (Hnth0 : nth_error
        (scalar_physical_checks cs eff acc pa len attrs) 0 =
        Some (pa, w, pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa)
          (Z.of_nat len) acc all_pmp_indices)).
      { assert (Hzero : (0 < (len / width_bytes w)%nat)%nat) by lia.
        rewrite Hplan. rewrite (nth_error_map_seq_index _ _ _ Hzero).
        replace (Z.of_nat 0 * width_bytes_Z w)%Z with 0%Z by reflexivity.
        rewrite ScalarAccessVirtualRead.add_addr_zero. reflexivity. }
      specialize (Hpre ltac:(lia) Hnth0).
      change (pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len)
        acc all_pmp_indices = true) in Hpre.
      rewrite Hfalse in Hpre. discriminate. }
    subst k.
    rewrite Hplan, nth_error_map_seq_index in Hnth by exact Hkcount.
    pose proof (f_equal (option_map (fun x => fst (fst x))) Hnth) as Hfaultopt.
    pose proof (f_equal (option_map (fun x => snd (fst x))) Hnth) as Hwidthopt.
    inversion Hfaultopt; subst fault.
    inversion Hwidthopt; subst kw.
    set (ok := pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa)
      (Z.of_nat len) acc all_pmp_indices).
    assert (Hok : ok = false) by (unfold ok; exact Hfalse).
    destruct (sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram pa
      (Z.of_nat len) eff acc Hpmp Hlegal
      ltac:(unfold bv_modulus; cbn; lia)) as [trace Hrun].
    change (sail_run (sail_scalar_physical_effects cfg)
      (Sail.pmpCheck (ST.Physaddr pa) (Z.of_nat len) (pmp_sail_access acc)
        (pmp_sail_priv eff))
      (s, mkSailPhysicalMemory rom ram) (scalar_pmp_result acc ok)
      (s, mkSailPhysicalMemory rom ram) trace) in Hrun.
    unfold scalar_pmp_result in Hrun. rewrite Hok in Hrun.
    replace (Z.of_nat 0 * width_bytes_Z w)%Z with 0%Z in * by reflexivity.
    exists 0%nat, len, 0.
    split; [lia|]. split; [lia|]. split; [exact Hsplit|].
    split; [lia|]. split.
    + replace (0 * Z.of_nat len)%Z with 0%Z by lia.
      repeat rewrite ScalarAccessVirtualRead.add_addr_zero. reflexivity.
    + split.
      * intros i Hi. lia.
      * exists trace. rewrite ScalarAccessVirtualRead.add_addr_zero. exact Hrun.
  - pose proof (sail_scalar_native_plan_agrees cs eff acc pa len attrs
      Hlen Hodd) as (sail_count & Hsplit & Hplan).
    assert (Hsailcount : sail_count = Z.of_nat count).
    { pose proof (sail_scalar_native_width_agrees pa len Hlen Hodd) as Hexpected.
      fold w in Hexpected. rewrite Hsplit in Hexpected. inversion Hexpected.
      unfold count. reflexivity. }
    rewrite Hsailcount, Nat2Z.id in Hplan.
    destruct (scalar_first_denied_index _ _ Hdenied)
      as (denied_nat & denied_width & Hnth & Hbefore).
    assert (Hcount : (denied_nat < count)%nat).
    { assert (Hnotnone : nth_error
          (scalar_physical_checks cs eff acc pa len attrs) denied_nat <> None)
          by (rewrite Hnth; discriminate).
      pose proof (proj1 (nth_error_Some _ _) Hnotnone) as Hbound.
      rewrite Hplan, length_map, length_seq in Hbound.
      unfold count. exact Hbound. }
    rewrite Hplan, nth_error_map_seq_index in Hnth by exact Hcount.
    assert (Hwidth : denied_width = w).
    { pose proof (f_equal (option_map (fun x => snd (fst x))) Hnth) as Hw.
      inversion Hw. reflexivity. }
    assert (Hfault : fault = @add_vec_int 64 pa
      (Z.of_nat denied_nat * width_bytes_Z w)).
    { pose proof (f_equal (option_map (fun x => fst (fst x))) Hnth) as Hf.
      inversion Hf. reflexivity. }
    set (denied := Z.of_nat denied_nat).
    set (addr := @add_vec_int 64 pa (denied * Z.of_nat (width_bytes w))).
    assert (Haddr : addr = fault).
    { unfold addr, denied. rewrite Hfault. reflexivity. }
    assert (Hok : pmp_check (csr_pmp cs) eff addr w acc = false).
    { rewrite Haddr, Hfault.
      pose proof (f_equal (option_map snd) Hnth) as Hd.
      inversion Hd. reflexivity. }
    assert (Hbytes : 0 <= Z.of_nat (width_bytes w) < bv_modulus 64).
    { destruct w; cbv [bv_modulus width_bytes Z.of_nat]; lia. }
    destruct (sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram addr
      (Z.of_nat (width_bytes w)) eff acc Hpmp Hlegal Hbytes) as [trace Hrun].
    change (sail_run (sail_scalar_physical_effects cfg)
      (Sail.pmpCheck (ST.Physaddr addr) (Z.of_nat (width_bytes w))
        (pmp_sail_access acc) (pmp_sail_priv eff))
      (s, mkSailPhysicalMemory rom ram)
      (scalar_pmp_result acc (pmp_check (csr_pmp cs) eff addr w acc))
      (s, mkSailPhysicalMemory rom ram) trace) in Hrun.
    unfold scalar_pmp_result in Hrun. rewrite Hok in Hrun.
    assert (Hpred : S (Nat.pred count) = count) by (destruct count; cbn; lia).
    exists (Nat.pred count), (width_bytes w), denied.
    rewrite Hpred. rewrite Hsailcount in Hsplit.
    split; [symmetry; exact Hcover |].
    split; [destruct w; cbn [width_bytes]; lia |].
    split; [exact Hsplit |].
    split; [unfold denied; lia |].
    split; [symmetry; exact Haddr |].
    split.
    + intros i Hi.
        assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
        assert (Hin : (Z.to_nat i < denied_nat)%nat).
        { apply Nat2Z.inj_lt. rewrite Hzi. exact (proj2 Hi). }
        set (p := @add_vec_int 64 pa (i * Z.of_nat (width_bytes w))).
        assert (Hnth_i : nth_error
          (scalar_physical_checks cs eff acc pa len attrs) (Z.to_nat i) =
          Some (p, w, pmp_check (csr_pmp cs) eff p w acc)).
        { rewrite Hplan, nth_error_map_seq_index by lia.
          unfold p. rewrite Hzi. unfold width_bytes_Z. reflexivity. }
        pose proof (Hbefore (Z.to_nat i) (p, w,
          pmp_check (csr_pmp cs) eff p w acc) Hin Hnth_i) as Hallow.
        change (pmp_check (csr_pmp cs) eff p w acc = true) in Hallow.
        assert (Hpbytes : 0 <= Z.of_nat (width_bytes w) < bv_modulus 64).
        { destruct w; cbv [bv_modulus width_bytes Z.of_nat]; lia. }
        destruct (sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram p
          (Z.of_nat (width_bytes w)) eff acc Hpmp Hlegal Hpbytes)
          as [tr Hallow_run].
        change (sail_run (sail_scalar_physical_effects cfg)
          (Sail.pmpCheck (ST.Physaddr p) (Z.of_nat (width_bytes w))
            (pmp_sail_access acc) (pmp_sail_priv eff))
          (s, mkSailPhysicalMemory rom ram)
          (scalar_pmp_result acc (pmp_check (csr_pmp cs) eff p w acc))
          (s, mkSailPhysicalMemory rom ram) tr) in Hallow_run.
        unfold scalar_pmp_result in Hallow_run. rewrite Hallow in Hallow_run.
        exists tr. exact Hallow_run.
    + rewrite <- Haddr. exists trace. exact Hrun.
Qed.

Definition sail_scalar_ram_store_pmp_denied_from_source_checks cfg rom cs s ram
    pa len attrs eff fault :=
  sail_scalar_ram_pmp_denied_from_source_checks cfg rom cs s ram pa len attrs eff AccStore fault.
