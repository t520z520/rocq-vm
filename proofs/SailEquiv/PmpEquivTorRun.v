(* ========================================================================= *)
(* Actual Sail pmpCheck run for one active TOR entry, whole-fit access       *)
(* ========================================================================= *)

(* Lifts the pure [PmpEquivTor.R_pmp_tor0] relation to the generated Sail
   [pmpCheck].  Entry 0 is the only active entry, is TOR, non-empty, and
   unlocked; the relation also fixes all 15 neighbours OFF on both sides.
   This file proves the successful whole-fit branch: the access lies wholly
   inside [0, 4 * pmpaddr0), does not wrap at 64 bits, and the entry permits
   the access.  The generated loop is unrolled once, the entry-0 match reaches
   the early-success return, and the OFF suffix is retained syntactically but
   not executed.  Partial/no-match branches are intentionally left for a
   later file. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailRun SailEarlyReturn RamReadAdapter PmpEquiv PmpEquivTor.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma pmpReadAddrReg0_runs base size s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpReadAddrReg 0) (s, ram) (sail_pmpaddr s 0) (s, ram) tr.
Proof.
  unfold sail_pmpaddr, Sail.pmpReadAddrReg.
  cbn.
  eexists.
  econstructor; [reflexivity|].
  econstructor; [reflexivity|].
  constructor.
Qed.

Lemma uint_bv_unsigned64 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Lemma and_ones_64 (a : mword 64) :
  and_vec a (not_vec (zeros 64)) = a.
Proof.
  apply bv_eq.
  unfold and_vec, not_vec, word_binop, word_unop, zeros.
  unfold MachineWord.and, MachineWord.not, MachineWord.zeros, MachineWord.Z_idx.
  cbn.
  rewrite bv_and_unsigned, bv_not_unsigned, bv_0_unsigned.
  cbn [bv_modulus].
  rewrite Z.lnot_0.
  rewrite bv_wrap_land, Z.land_m1_l, Z.land_ones by lia.
  rewrite Z.mod_small by apply bv_unsigned_in_range.
  reflexivity.
Qed.

Lemma pmpTORBound_zero (a : mword 64) : Sail.pmpTORBound a 0 = a.
Proof.
  unfold Sail.pmpTORBound.
  unfold Sail.xlen, Sail.ones, Sail.sail_ones, zeros, Sail.zero_extend'.
  change (Z.min 0 64) with 0.
  cbn [Operators_mwords.zero_extend Operators_mwords.extz_vec MachineWord.zero_extend MachineWord.Z_idx MachineWord.idx_Z].
  assert (Hz : zero_extend (not_vec (MachineWord.zeros (Z.to_N 0))) 64 = zeros 64)
    by (apply bv_eq; vm_compute; reflexivity).
  rewrite Hz.
  apply and_ones_64.
Qed.

Lemma uint_zeros64 : @Operators_mwords.uint 64 (Sail.zeros' 64) = 0.
Proof.
  rewrite uint_bv_unsigned64. unfold Sail.zeros', zeros, MachineWord.zeros, MachineWord.Z_idx.
  cbn. rewrite bv_0_unsigned. reflexivity.
Qed.

Lemma sail_pmpRangeMatch_full lo hi addr len :
  lo <= addr ->
  0 < len ->
  addr + len <= hi ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_Match.
Proof.
  intros Hlo Hlen Hhi.
  unfold Sail.pmpRangeMatch.
  assert (H1 : Z.leb (addr + len) lo = false)
    by (apply Z.leb_gt; lia).
  assert (H2 : Z.leb hi addr = false)
    by (apply Z.leb_gt; lia).
  assert (H3 : Z.leb lo addr = true)
    by (apply Z.leb_le; lia).
  assert (H4 : Z.leb (addr + len) hi = true)
    by (apply Z.leb_le; lia).
  rewrite H1, H2, H3, H4. reflexivity.
Qed.

Lemma uint_to_bits_width w :
  @Operators_mwords.uint 64 (Sail.to_bits 64 (width_bytes_Z w)) = width_bytes_Z w.
Proof.
  destruct w; vm_compute; reflexivity.
Qed.

Lemma width_bytes_Z_pos w : 0 < width_bytes_Z w.
Proof. unfold width_bytes_Z, width_bytes. destruct w; cbn; lia. Qed.

Lemma pmpMatchAddr_tor_full pa w cfg addr0 :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 1 ->
  0 < @Operators_mwords.uint 64 addr0 ->
  @Operators_mwords.uint 64 pa + width_bytes_Z w <=
    4 * @Operators_mwords.uint 64 addr0 ->
  Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
    cfg addr0 (Sail.zeros' 64) = ST.returnM ST.PMP_Match.
Proof.
  intros Hcfg Hpos Hfit.
  unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hcfg.
  change (Sail.pmpAddrMatchType_encdec_backwards (Z_to_bv 2 1)) with ST.TOR.
  cbn beta iota.
  rewrite !pmpTORBound_zero.
  assert (Hzero : Sail.zopz0zKzJ_u (Sail.zeros' 64) addr0 = false).
  { unfold Sail.zopz0zKzJ_u. rewrite uint_zeros64.
    destruct (Z.geb 0 (@Operators_mwords.uint 64 addr0)) eqn:E;
      [|reflexivity].
    apply Z.geb_le in E. lia. }
  rewrite Hzero, uint_zeros64.
  cbn beta iota.
  replace (@Operators_mwords.uint 64 addr0 * 4) with
    (4 * @Operators_mwords.uint 64 addr0) by lia.
  rewrite uint_to_bits_width.
  change (0 * 4) with 0.
  rewrite (sail_pmpRangeMatch_full 0 (4 * @Operators_mwords.uint 64 addr0)
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w));
    [reflexivity|apply (proj1 (uint_range pa ltac:(lia)))|
     apply width_bytes_Z_pos|lia].
Qed.


Definition pmp_loop_body (pa : ST.physaddr) width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege)
    (i : Z) (_ : unit) : ST.Defs.monadR (option ST.ExceptionType)
      ST.exception unit :=
  ST.Defs.bind
    (if i >? 0
     then ST.Defs.liftR (Sail.pmpReadAddrReg (i - 1))
     else ST.Defs.returnR (option ST.ExceptionType) (Sail.zeros' 64))
    (fun prev_pmpaddr =>
      ST.Defs.bind
        (ST.Defs.liftR
          (ST.Defs.read_reg
            (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)))
        (fun w__1 =>
          let cfg := Values.vec_access_dec w__1 i in
          ST.Defs.bind
            (ST.Defs.liftR (Sail.pmpReadAddrReg i))
            (fun w__2 =>
              ST.Defs.bind
                (ST.Defs.liftR
                  (Sail.pmpMatchAddr pa (Sail.to_bits 64 width0)
                    cfg w__2 prev_pmpaddr))
                (fun w__3 =>
                  match w__3 with
                  | ST.PMP_NoMatch =>
                      ST.Defs.returnR (option ST.ExceptionType) tt
                  | ST.PMP_PartialMatch =>
                      ST.Defs.bind
                        (ST.Defs.liftR
                          (Sail.accessFaultFromAccessType access))
                        (fun w__4 => ST.Defs.early_return (Some w__4))
                  | ST.PMP_Match =>
                      ST.Defs.bind
                        (ST.Defs.or_boolM
                          (ST.Defs.liftR (Sail.pmpCheckRWX cfg access))
                          (ST.Defs.returnR (option ST.ExceptionType)
                            (Instances.generic_eq priv ST.Machine &&
                             ST.not (Sail.pmpLocked cfg))))
                        (fun w__6 =>
                          ST.Defs.bind
                            (if w__6
                             then ST.Defs.returnR (option ST.ExceptionType) None
                             else ST.Defs.bind
                               (ST.Defs.liftR
                                 (Sail.accessFaultFromAccessType access))
                               (fun w__7 =>
                                 ST.Defs.returnR (option ST.ExceptionType)
                                   (Some w__7)))
                            (fun w__8 => ST.Defs.early_return w__8))
                  end)))).


Local Lemma sail_run_inv {S R} (handle : effect_handler_on S) (m : ST.M R)
    s r s' tr :
  sail_run handle m s r s' tr ->
  match m with
  | SI.Ret x => r = x /\ s' = s /\ tr = nil
  | SI.Next oc k => exists v s1 tr0,
      tr = SI.IEvent oc v :: tr0 /\ handle _ oc s = Some (v, s1) /\
      sail_run handle (k v) s1 r s' tr0
  end.
Proof.
  destruct 1; [repeat split; reflexivity |
    exists v, s1, tr; repeat split; assumption].
Qed.

Local Lemma sail_run_catch_bind_assoc {S A B R} (handle : effect_handler_on S)
    (m : ST.MR R A) (f : A -> ST.MR R B) (g : B -> ST.MR R R)
    s r s' tr :
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind m (fun x => ST.Defs.bind (f x) g))) s r s' tr ->
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind (ST.Defs.bind m f) g)) s r s' tr.
Proof.
  revert s r s' tr.
  induction m as [x|T oc k IH]; intros s r s' tr Hrun.
  - exact Hrun.
  - destruct oc.
    all: try (match goal with e : (_ + _)%type |- _ => destruct e as [r0|e0]; exact Hrun end).
    all: cbn [ST.Defs.catch_early_return ST.Defs.try_catch ST.Defs.bind
      ST.Interface.iMon_bind] in Hrun |- *.
    all: apply sail_run_inv in Hrun as (v & s1 & tr0 & -> & Hh & Hnext).
    all: econstructor; [exact Hh | apply IH; exact Hnext].
Qed.




Definition pmp_tor0_after_addr (pa : ST.physaddr) width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege)
    (cfg : mword 8) (w2 : mword 64) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception unit :=
  ST.Defs.bind
    (ST.Defs.liftR
      (Sail.pmpMatchAddr pa (Sail.to_bits 64 width0) cfg w2 (Sail.zeros' 64)))
    (fun w__3 =>
      match w__3 with
      | ST.PMP_NoMatch => ST.Defs.returnR (option ST.ExceptionType) tt
      | ST.PMP_PartialMatch =>
          ST.Defs.bind
            (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
            (fun w__4 => ST.Defs.early_return (Some w__4))
      | ST.PMP_Match =>
          ST.Defs.bind
            (ST.Defs.or_boolM
              (ST.Defs.liftR (Sail.pmpCheckRWX cfg access))
              (ST.Defs.returnR (option ST.ExceptionType)
                (Instances.generic_eq priv ST.Machine &&
                 ST.not (Sail.pmpLocked cfg))))
            (fun w__6 =>
              ST.Defs.bind
                (if w__6
                 then ST.Defs.returnR (option ST.ExceptionType) None
                 else ST.Defs.bind
                   (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                   (fun w__7 =>
                     ST.Defs.returnR (option ST.ExceptionType) (Some w__7)))
                (fun w__8 => ST.Defs.early_return w__8))
      end).

Definition pmp_tor0_after_cfg (pa : ST.physaddr) width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege)
    (w1 : ST.Arch.reg_type (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception unit :=
  ST.Defs.bind (ST.Defs.liftR (Sail.pmpReadAddrReg 0))
    (fun w__2 =>
      pmp_tor0_after_addr pa width0 access priv
        (Values.vec_access_dec w1 0) w__2).

Definition pmp_tor0_body0 (pa : ST.physaddr) width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception unit :=
  ST.Defs.bind
    (ST.Defs.liftR
      (ST.Defs.read_reg (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)))
    (fun w__1 => pmp_tor0_after_cfg pa width0 access priv w__1).

Lemma pmp_tor0_body0_is_loop_body pa w access priv :
  pmp_tor0_body0 (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) =
  pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) 0 tt.
Proof.
  unfold pmp_tor0_body0, pmp_tor0_after_cfg, pmp_tor0_after_addr,
    pmp_loop_body.
  change (Z.gtb 0 0) with false.
  cbn beta iota.
  rewrite mr_bind_return.
  reflexivity.
Qed.


Lemma run_lift_then_catch_left {S A B R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.Defs.monadR R ST.exception B)
    (g : B -> ST.Defs.monadR R ST.exception R)
    s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind (k a) g)) sm r s' tk ->
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) k) g))
    s r s' (tm ++ tk)%list.
Proof.
  intros Hm Hk.
  eapply sail_run_catch_bind_assoc.
  eapply run_lift_then_catch;
    [exact no_extra | exact Hm | exact Hk].
Qed.

Lemma catch_bind_early_return {A R} (r : R)
    (k : A -> ST.Defs.monadR R ST.exception R) :
  ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.early_return r) k) =
  ST.Defs.returnm r.
Proof.
  unfold ST.Defs.catch_early_return, ST.Defs.early_return, ST.Defs.bind,
    ST.Defs.try_catch, ST.Interface.iMon_bind.
  cbn. reflexivity.
Qed.

Lemma pmp_tor0_loop_full_runs base size s ram pa w access priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType))
    (Hcfg : Sail._get_Pmpcfg_ent_A (sail_pmpcfg s 0) = Z_to_bv 2 1)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) access = true)
    (Hfit : @Operators_mwords.uint 64 pa + width_bytes_Z w <=
      4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0)) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) None (s, ram) tr.
Proof.
  unfold sail_pmpcfg in Hcfg, Hperm.
  assert (Hbody :
    exists tr,
      sail_run (registers_and_ram_reads base size)
        (ST.Defs.catch_early_return
          (ST.Defs.bind
            (pmp_tor0_body0 (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv))
            (fun _ =>
              ST.Defs.bind
                (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
                  (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
                    (pmp_sail_access access) (pmp_sail_priv priv)))
                (fun _ => d))))
        (s, ram) None (s, ram) tr).
  { destruct (pmpReadAddrReg0_runs base size s ram) as [tread Hread].
    eexists.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    cbn beta iota.
    unfold pmp_tor0_after_cfg. cbn beta iota.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | exact Hread |].
    cbn beta iota.
    unfold pmp_tor0_after_addr. cbn beta iota.
    rewrite (pmpMatchAddr_tor_full pa w
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) 0)
      (sail_pmpaddr s 0) Hcfg).
    2: { pose proof (proj1 (uint_range pa ltac:(lia))) as Hpa.
         pose proof (width_bytes_Z_pos w) as Hw.
         destruct (uint_range (sail_pmpaddr s 0) ltac:(lia)) as [Hulo Huhi].
         lia. }
    2: exact Hfit.
    rewrite sail_perm_eq, Hperm.
    unfold ST.Defs.or_boolM.
    rewrite !mr_lift_return, !mr_bind_return, !mr_bind_returnm.
    rewrite mr_bind_return.
    rewrite catch_bind_early_return.
    cbn [ST.Defs.returnm]. apply SailRunRet.
  }
  destruct Hbody as [tr Hbody].
  eexists.
  change (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
    (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv)))
    with (ST.Defs.foreach_ZM_up' 0 15 1 (S 15) tt
      (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv))).
  rewrite (ST.Defs.unroll_foreach_ZM_up' (option ST.ExceptionType + ST.exception)%type unit 0 15 1 15 tt
    (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv))
    ltac:(lia)).
  cbn [ST.Defs.bind0].
  rewrite <- (pmp_tor0_body0_is_loop_body pa w access priv).
  eapply (sail_run_catch_bind_assoc
    (registers_and_ram_reads base size)
    (pmp_tor0_body0 (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv))
    (fun _ => ST.Defs.foreach_ZM_up' 1 15 1 15 tt
      (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv)))
    (fun _ => d)).
  exact Hbody.
Qed.

Theorem sail_pmpCheck_tor0_full_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) acc = true)
    (Hfit : @Operators_mwords.uint 64 pa + width_bytes_Z w <=
      4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (Hnowrap : @Operators_mwords.uint 64 pa + width_bytes_Z w < 2 ^ 64) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) None (s, ram) tr.
Proof.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  eapply (pmp_tor0_loop_full_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)))
    (r_sail_mode0 st s H) Hperm Hfit).
Qed.
