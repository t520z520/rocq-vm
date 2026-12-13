From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailByteAssembly SailPlainRamRead RamReadAdapter BareFetch SailBareTranslate.

Open Scope Z_scope.

Local Lemma add_addr_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma run_lift_then_catch4 {S A B C D R} (handler : effect_handler_on S)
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

(* A symbolic one-chunk read. PMA, PMP, the split decision, and the MMIO
   exclusion are actual generated Sail computations in the premises.
   Disjoint checks carry separate traces, not just booleans. *)
Theorem sail_checked_mem_read4_from_checks base size p pbmt priv pa s ram info
    t_pma t_pmp t_mmio :
  let access := sail_plain_ram_access p in
  let addr := ST.Physaddr pa in
  range_contains base size pa W4 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.check_pma_with_pmp_priority access pbmt priv addr 4 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 4 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run (registers_and_ram_reads base size) (Sail.pmpCheck addr 4 access priv)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_ram_reads base size) (Sail.within_mmio_readable addr 4)
    (s, ram) false (s, ram) t_mmio ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.checked_mem_read access pbmt priv addr 4 false false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W4, tt)) (s, ram) tr.
Proof.
  intros access addr Hrange Hpma Hsplit Hpmp Hmmio. unfold access, addr in *.
  pose proof (sail_read_plain_ram_exact base size p pa W4 s ram Hrange) as Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 4) with 0. rewrite !add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4; [intros; reflexivity | exact Hread |].
  cbn beta iota zeta.
  try rewrite !autocast_refl.
  rewrite !mr_bind_return. cbn beta iota zeta.
  rewrite ?sail_update_full32.
  constructor.
Qed.

Theorem sail_mem_read4_from_checks base size p pbmt priv pa s ram info
    t_pma t_pmp t_mmio :
  let access := sail_plain_ram_access p in
  let addr := ST.Physaddr pa in
  range_contains base size pa W4 = true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.check_pma_with_pmp_priority access pbmt priv addr 4 false)
    (s, ram) (Values.Ok info) (s, ram) t_pma ->
  Sail.split_misaligned addr 4 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run (registers_and_ram_reads base size) (Sail.pmpCheck addr 4 access priv)
    (s, ram) None (s, ram) t_pmp ->
  sail_run (registers_and_ram_reads base size) (Sail.within_mmio_readable addr 4)
    (s, ram) false (s, ram) t_mmio ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.mem_read access pbmt priv addr 4 false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W4)) (s, ram) tr.
Proof.
  intros access addr Hrange Hpma Hsplit Hpmp Hmmio.
  destruct (sail_checked_mem_read4_from_checks base size p pbmt priv pa s ram info
    t_pma t_pmp t_mmio Hrange Hpma Hsplit Hpmp Hmmio) as [tr Htr].
  eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Htr |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - constructor.
Qed.

Local Lemma uint_bv_unsigned64 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Lemma sail_split_misaligned_aligned4 (pa : paddr) exp spl :
  Z.rem (bv_unsigned pa) 4 = 0 ->
  Sail.split_misaligned (ST.Physaddr pa) 4 exp spl = ST.returnM (1, 4).
Proof.
  intro Hrem. unfold Sail.split_misaligned.
  change (if 64 =? 32 then 34 else 64) with 64.
  rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb]. rewrite orb_true_r. reflexivity.
Qed.

Lemma sail_within_mmio_readable_non_mmio base size s ram (pa : mword 64) :
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + 4 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, ram) false (s, ram) tr.
Proof.
  intros Hhtif Hclint Hsig.
  unfold Sail.within_mmio_readable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, Sail.within_sig, Sail.within_htif_readable,
    Sail.within_htif_writable, ST.Defs.or_boolM, ST.Defs.and_boolM.
  change (ST.not Sail.plat_have_clint) with false.
  change (ST.not Sail.plat_have_sig) with false.
  cbn beta iota.
  assert (Hclint_b : (if Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095
                      then false
                      else (Operators_mwords.uint Sail.plat_clint_base <=? Operators_mwords.uint pa) &&
                           (Operators_mwords.uint pa + Sail.__id 4 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id 4 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  eexists.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
Qed.

Lemma sail_check_pma_ifetch_aligned4 base size s ram priv (pa : mword 64) r :
  Z.rem (@bv_unsigned 64%N pa) 4 = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) ST.PBMT_PMA priv (ST.Physaddr pa) 4 false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr.
Proof.
  intros Hrem Hmatch Hexec.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists.
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hexec.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite Hexec. cbn [ST.not].
    unfold Sail.mag_pma_check.
    change (Sail.is_mag_applicable_access (ST.InstructionFetch tt) 4) with (ST.returnM false).
    change (ST.Defs.bind (ST.returnM false)) with
      (fun k : bool -> ST.M (Values.result (ST.Splittability * Z) ST.misaligned_exception) => k false).
    cbn beta.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
Qed.

Local Lemma pmpMatchAddr_off pa w cfg pmpaddr prev_pmpaddr :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 0 ->
  Sail.pmpMatchAddr pa w cfg pmpaddr prev_pmpaddr = ST.returnM ST.PMP_NoMatch.
Proof.
  intro Hoff. destruct pa as [pa]. unfold Sail.pmpMatchAddr. cbn zeta. rewrite Hoff.
  change (Sail.pmpAddrMatchType_encdec_backwards (Z_to_bv 2 0)) with ST.OFF.
  reflexivity.
Qed.

Local Lemma pmpReadAddrReg_runs base size s ram i :
  exists v tr,
    sail_run (registers_and_ram_reads base size) (Sail.pmpReadAddrReg i)
      (s, ram) v (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg.
  eexists. eexists.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  constructor.
Qed.

Local Lemma sail_run_inv {S R} (handle : effect_handler_on S) (m : ST.M R) s r s' tr :
  sail_run handle m s r s' tr ->
  match m with
  | SI.Ret x => r = x /\ s' = s /\ tr = nil
  | SI.Next oc k => exists v s1 tr0,
      tr = SI.IEvent oc v :: tr0 /\ handle _ oc s = Some (v, s1) /\ sail_run handle (k v) s1 r s' tr0
  end.
Proof.
  destruct 1; [repeat split; reflexivity | exists v, s1, tr; repeat split; assumption].
Qed.

Local Lemma sail_run_catch_bind_assoc {S A B R} (handle : effect_handler_on S)
    (m : ST.MR R A) (f : A -> ST.MR R B) (g : B -> ST.MR R R) s r s' tr :
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind m (fun x => ST.Defs.bind (f x) g))) s r s' tr ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind m f) g)) s r s' tr.
Proof.
  revert s r s' tr.
  induction m as [x|T oc k IH]; intros s r s' tr Hrun.
  - exact Hrun.
  - destruct oc.
    all: try (match goal with e : (_ + _)%type |- _ => destruct e as [r0|e0]; exact Hrun end).
    all: cbn [ST.Defs.catch_early_return ST.Defs.try_catch ST.Defs.bind ST.Interface.iMon_bind] in Hrun |- *.
    all: apply sail_run_inv in Hrun as (v & s1 & tr0 & -> & Hh & Hnext).
    all: econstructor; [exact Hh | apply IH; exact Hnext].
Qed.

Local Lemma foreach_pmp_off_loop base size s ram pa width0 access :
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  forall n from,
    0 <= from ->
    from + Z.of_nat n = 16 ->
    exists tr,
      sail_run (registers_and_ram_reads base size)
        (ST.Defs.catch_early_return
          (ST.Defs.bind0
            (ST.Defs.foreach_ZM_up' from 15 1 n tt
              (fun i (_ : unit) =>
                ST.Defs.bind
                  (if i >? 0
                   then ST.Defs.liftR (Sail.pmpReadAddrReg (i - 1))
                   else ST.Defs.returnR (option ST.ExceptionType) (Sail.zeros' 64))
                  (fun prev_pmpaddr =>
                    ST.Defs.bind
                      (ST.Defs.liftR (ST.Defs.read_reg (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)))
                      (fun w__1 =>
                        let cfg := Values.vec_access_dec w__1 i in
                        ST.Defs.bind
                          (ST.Defs.liftR (Sail.pmpReadAddrReg i))
                          (fun w__2 =>
                            ST.Defs.bind
                              (ST.Defs.liftR (Sail.pmpMatchAddr pa width0 cfg w__2 prev_pmpaddr))
                              (fun w__3 =>
                                match w__3 with
                                | ST.PMP_NoMatch => ST.Defs.returnR (option ST.ExceptionType) tt
                                | ST.PMP_PartialMatch =>
                                    ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                                      (fun w__4 => ST.Defs.early_return (Some w__4))
                                | ST.PMP_Match =>
                                    ST.Defs.bind
                                      (ST.Defs.or_boolM (ST.Defs.liftR (Sail.pmpCheckRWX cfg access))
                                        (ST.Defs.returnR (option ST.ExceptionType)
                                          (Instances.generic_eq ST.Machine ST.Machine &&
                                           ST.not (Sail.pmpLocked cfg))))
                                      (fun w__6 =>
                                        ST.Defs.bind
                                          (if w__6
                                           then ST.Defs.returnR (option ST.ExceptionType) None
                                           else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                                                  (fun w__7 => ST.Defs.returnR (option ST.ExceptionType) (Some w__7)))
                                          (fun w__8 => ST.Defs.early_return w__8))
                                end))))))
            (if Instances.generic_eq ST.Machine ST.Machine
             then ST.Defs.returnR (option ST.ExceptionType) None
             else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                    (fun w__9 => ST.Defs.returnR (option ST.ExceptionType) (Some w__9)))))
        (s, ram) None (s, ram) tr.
Proof.
  intros Hoff n. induction n as [|n IH]; intros from Hlo Hhi.
  - cbn [ST.Defs.foreach_ZM_up' ST.Defs.bind0 ST.Defs.bind].
    rewrite eq_machine_machine.
    destruct (from <=? 15); cbn [ST.Interface.iMon_bind ST.Defs.returnm]; eexists; constructor.
  - cbn [ST.Defs.foreach_ZM_up'].
    destruct (from <=? 15) eqn:Hle.
    + assert (Hfrom : 0 <= from < 16) by (apply Z.leb_le in Hle; lia).
      destruct (pmpReadAddrReg_runs base size s ram (from - 1)) as (vprev & tprev & Hprev).
      destruct (pmpReadAddrReg_runs base size s ram from) as (vcur & tcur & Hcur).
      destruct (IH (from + 1) ltac:(lia) ltac:(lia)) as [trest Hrest].
      destruct (from >? 0).
      * eexists.
        unfold ST.Defs.bind0 in *.
        apply sail_run_catch_bind_assoc.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity | exact Hprev |].
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity | exact Hcur |].
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity |
          rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
      * eexists.
        unfold ST.Defs.bind0 in *.
        apply sail_run_catch_bind_assoc.
        apply sail_run_catch_bind_assoc.
        rewrite mr_bind_return.
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity | exact Hcur |].
        cbn beta iota.
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch; [intros; reflexivity |
          rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
    + cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm].
      rewrite eq_machine_machine. eexists. constructor.
Qed.

Lemma sail_pmpCheck_off_runs base size s ram pa access :
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) 4 access ST.Machine)
      (s, ram) None (s, ram) tr.
Proof.
  intro Hoff.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  apply foreach_pmp_off_loop; [exact Hoff | lia | reflexivity].
Qed.

Theorem sail_mem_read4_ifetch_bare_machine base size s ram pa r :
  range_contains base size pa W4 = true ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA ST.Machine (ST.Physaddr pa) 4 false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa W4)) (s, ram) tr.
Proof.
  intros Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp.
  destruct (sail_check_pma_ifetch_aligned4 base size s ram ST.Machine pa r Hrem Hmatch Hexec) as [tpma Hpma].
  destruct (sail_pmpCheck_off_runs base size s ram pa (ST.InstructionFetch tt) Hpmp) as [tpmp Hpmp_run].
  destruct (sail_within_mmio_readable_non_mmio base size s ram pa Hhtif Hclint Hsig) as [tmmio Hmmio].
  eapply (sail_mem_read4_from_checks base size PlainFetch ST.PBMT_PMA ST.Machine pa s ram
    {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
       ST.Phys_Mem_Access_Info_granule_size_exp := 0 |}
    tpma tpmp tmmio Hrange Hpma); [| exact Hpmp_run | exact Hmmio].
  apply sail_split_misaligned_aligned4, Hrem.
Qed.
