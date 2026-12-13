From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield FetchWordAgreement BareFetch SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead SailPlainRamRead
  MemComposition RamChunks RamReadAdapter PCBridge ClockBridge JumpAlignment
  RvcDecode RvcFetch RvcComposition RvcFetchHalfwordPC.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The actual two-byte fetch wrapper.  It is the width-2 twin of        *)
(* [sail_fetch_bytes4_from_read]; the effectful prefix is unchanged.    *)
(* ------------------------------------------------------------------ *)

Local Ltac fetch_phys_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac fetch_phys_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_fetch_bytes2_from_read base size start addr s0 s1 s2 s3 ram
    eff pa pbmt (half : word16) te tx tm :
  sail_run (registers_and_ram_reads base size)
    (Sail.effectivePrivilege sail_fetch_access (ST.register_lookup sail_mstatus_reg s0)
      (ST.register_lookup sail_priv_reg s0))
    (s0, ram) eff (s1, ram) te ->
  sail_run (registers_and_ram_reads base size)
    (Sail.translateAddr (ST.Virtaddr addr) sail_fetch_access eff)
    (s1, ram) (Values.Ok (pa, pbmt, tt)) (s2, ram) tx ->
  sail_run (registers_and_ram_reads base size)
    (Sail.mem_read sail_fetch_access pbmt eff pa 2 false false false)
    (s2, ram) (Values.Ok half) (s3, ram) tm ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch_bytes start addr 2)
      (s0, ram) (ST.FetchBytes_Success (width := 2) half) (s3, ram) tr.
Proof.
  intros He Hx Hm. eexists.
  unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return.
  fetch_phys_reg. fetch_phys_reg. fetch_phys_step He.
  fetch_phys_step Hx. rewrite mr_bind_return.
  cbn beta iota zeta. fetch_phys_step Hm.
  rewrite autocast_refl. constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* The width-2 RAM payload is exactly the bare-machine halfword.        *)
(* ------------------------------------------------------------------ *)

Lemma sail_plain_ram_payload_half ram pc :
  sail_plain_ram_payload ram pc W2 = ram_half ram pc.
Proof.
  apply bv_eq.
  unfold sail_plain_ram_payload, ram_half, le_bytes_to_word64.
  cbn [width_bytes_Z width_bytes].
  set (y := little_endian_to_bv 8 (mem_read_bytes ram pc 2)).
  change (MachineWord.MachineWord.Z_idx (8 * width_bytes_Z W2)) with 16%N.
  assert (H16 : 0 <= y < 2 ^ 16).
  { subst y. pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pc 2)) as Hb.
    change (length (mem_read_bytes ram pc 2)) with
      (@length byte (mem_read_bytes ram pc 2)) in Hb.
    rewrite length_mem_read_bytes in Hb.
    change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pc 2) < 2 ^ (2 * 8)) in Hb.
    lia. }
  assert (H64 : 0 <= y < 2 ^ 64) by lia.
  rewrite (Z_to_bv_small 16 y H16).
  rewrite bv_extract_0_unsigned.
  rewrite (Z_to_bv_small 64 y H64).
  rewrite bv_wrap_small by (change (0 <= y < 2 ^ 16); lia).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Instruction-fetch PMA check for an aligned access of any width.      *)
(* This is the width-generic form of the aligned-4 fetch check.         *)
(* ------------------------------------------------------------------ *)

Local Lemma uint_bv_unsigned64_2 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Lemma sail_check_pma_ifetch_aligned_width base size s ram priv (pa : mword 64)
    (width0 : Z) r :
  Z.rem (@bv_unsigned 64%N pa) width0 = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width0 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) ST.PBMT_PMA priv
        (ST.Physaddr pa) width0 false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr.
Proof.
  intros Hrem Hmatch Hexec.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists.
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity |
      econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hexec.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite Hexec. cbn [ST.not].
    unfold Sail.mag_pma_check.
    change (Sail.is_mag_applicable_access (ST.InstructionFetch tt) width0)
      with (ST.returnM false).
    change (ST.Defs.bind (ST.returnM false)) with
      (fun k : bool -> ST.M (Values.result (ST.Splittability * Z)
        ST.misaligned_exception) => k false).
    cbn beta.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64_2, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
Qed.

Local Lemma run_lift_then_catch4_2 {S A B C D R} (handler : effect_handler_on S)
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

Local Lemma add_addr_zero_2 (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma assert_true_returns_2 msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma bv0_unsigned_2 (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma concat_zero_hi_2 n (z : bv 0) (v : bv n) :
  bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned_2, Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.

Local Lemma concat_zero_lo_2 n (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned_2, Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma sail_update_full_width_2 (w : AccessWidth)
    (initial word : mword (8 * width_bytes_Z w)) :
  @update_subrange_vec_dec (8 * width_bytes_Z w) initial
    (8 * width_bytes_Z w - 1) 0 (autocast (T := mword) word) = word.
Proof.
  destruct w; cbn [width_bytes_Z Z.mul Z.sub];
    rewrite autocast_refl;
    unfold update_subrange_vec_dec; rewrite !autocast_refl;
    unfold to_word_idx; rewrite !MachineWord.cast_idx_refl;
    unfold MachineWord.update_slice, MachineWord.slice;
    first [
      change (bv_concat 8 (bv_extract 8 0 initial) (bv_concat 8 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 16 (bv_extract 16 0 initial) (bv_concat 16 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 32 (bv_extract 32 0 initial) (bv_concat 32 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 64 (bv_extract 64 0 initial) (bv_concat 64 word (bv_extract 0 0 initial)) = word) ];
    now rewrite concat_zero_hi_2, concat_zero_lo_2.
Qed.

(* ------------------------------------------------------------------ *)
(* The real width-generic instruction fetch read in Bare machine mode.  *)
(* PMA executable permission, PMP-off, MMIO exclusion and RAM contents  *)
(* are all actual inputs; no physical run is assumed.                   *)
(* ------------------------------------------------------------------ *)

Theorem sail_mem_read_ifetch_bare_machine base size s ram pa w r :
  range_contains base size pa w = true ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + width_bytes_Z w ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + width_bytes_Z w ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA ST.Machine
        (ST.Physaddr pa) (width_bytes_Z w) false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa w)) (s, ram) tr.
Proof.
  intros Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp.
  assert (Hw_pos : 0 <= width_bytes_Z w <= 8)
    by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (sail_check_pma_ifetch_aligned_width base size s ram ST.Machine pa
    (width_bytes_Z w) r Hrem Hmatch Hexec) as [tpma Hpma].
  destruct (sail_pmpCheck_off_runs_width base size s ram pa (width_bytes_Z w)
    (ST.InstructionFetch tt) Hpmp) as [tpmp Hpmp_run].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa
    (width_bytes_Z w) Hw_pos Hhtif Hclint Hsig) as [tmmio Hmmio].
  pose proof (sail_read_plain_ram_exact base size PlainFetch pa w s ram Hrange)
    as Hread_run.
  eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind with
    (v := Values.Ok (sail_plain_ram_payload ram pa w, tt));
    [| cbn [Sail.MemoryOpResult_drop_meta]; constructor ].
  eapply sail_run_bind; [| constructor ].
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned by exact Hrem.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns_2, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  rewrite Z.mul_0_l, add_addr_zero_2.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp_run |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4_2; [intros; reflexivity | exact Hread_run |].
  cbn beta iota zeta.
  try rewrite !autocast_refl.
  rewrite !mr_bind_return. cbn beta iota zeta.
  rewrite sail_update_full_width_2.
  set (zsub := Z.sub 1 1).
  vm_compute in zsub.
  unfold zsub in *.
  set (zbool := Z.eqb 0 0).
  vm_compute in zbool.
  unfold zbool in *.
  cbn beta iota zeta.
  try rewrite !mr_bind_return.
  rewrite mr_bind_returnm.
  try rewrite !autocast_refl.
  cbn beta iota zeta.
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* A PC congruent to 2 modulo 4 is halfword aligned, has bit 1 set,     *)
(* and is not four-byte aligned.                                        *)
(* ------------------------------------------------------------------ *)

Local Lemma mod4_two_low_bits (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 2 ->
  Z.rem (bv_unsigned pc) 2 = 0 /\
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false /\
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true /\
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false.
Proof.
  intro Hrem4.
  assert (Hnonneg : 0 <= bv_unsigned pc)
    by (pose proof (bv_unsigned_in_range 64 pc); lia).
  assert (Hmod : bv_unsigned pc mod 4 = 2).
  { rewrite Z.rem_mod_nonneg in Hrem4 by lia. exact Hrem4. }
  assert (Hq : bv_unsigned pc = 4 * (bv_unsigned pc / 4) + 2).
  { pose proof (Z.div_mod (bv_unsigned pc) 4 ltac:(lia)) as Hd.
    rewrite Hmod in Hd. lia. }
  assert (Hdiv2 : bv_unsigned pc / 2 = 2 * (bv_unsigned pc / 4) + 1).
  { assert (Ha2 : bv_unsigned pc = 2 * (2 * (bv_unsigned pc / 4) + 1)) by lia.
    symmetry.
    exact (Z.div_unique_exact (bv_unsigned pc) 2
      (2 * (bv_unsigned pc / 4) + 1) ltac:(lia) Ha2). }
  assert (Hmod2 : bv_unsigned pc mod 2 = 0).
  { pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hd.
    rewrite Hdiv2 in Hd. lia. }
  assert (Hbit1mod : (bv_unsigned pc / 2) mod 2 = 1).
  { rewrite Hdiv2.
    replace (2 * (bv_unsigned pc / 4) + 1)
      with (1 + (bv_unsigned pc / 4) * 2) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  split; [|split; [|split]].
  - rewrite Z.rem_mod_nonneg by lia. exact Hmod2.
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec,
      MachineWord.MachineWord.slice.
    apply Bool.negb_false_iff, bool_decide_eq_true, bv_eq. cbn.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    change (bv_wrap 1 (bv_unsigned pc) = 0).
    change (bv_wrap 1 (bv_unsigned pc)) with (bv_unsigned pc mod 2).
    exact Hmod2.
  - unfold neq_vec, access_vec_dec, Values.access_mword_dec,
      MachineWord.MachineWord.slice.
    apply Bool.negb_true_iff, eq_vec_false_iff. intro Heq.
    apply (f_equal bv_unsigned) in Heq. cbn in Heq.
    rewrite bv_extract_unsigned, Z.shiftr_div_pow2 in Heq by lia.
    change ((bv_unsigned pc / 2) mod 2 = 0) in Heq.
    rewrite Hbit1mod in Heq. discriminate Heq.
  - unfold Sail.is_aligned_vaddr, Sail.bits_of_virtaddr,
      Operators_mwords.uint, MachineWord.MachineWord.word_to_N. cbn.
    rewrite Z2N.id by apply bv_unsigned_in_range.
    rewrite Hrem4. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The actual two-byte fetch on the 2-mod-4 PC path, from the real     *)
(* Bare/PMP/PMA/profile/RAM state.  The physical read is constructed,   *)
(* not assumed; [RvcFetchHalfwordPC] then supplies the control path.    *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_bytes2_halfword_bare_machine_physical base size s ram r :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tb,
    sail_run (registers_and_ram_reads base size) (Sail.fetch_bytes pc pc 2)
      (s, ram) (ST.FetchBytes_Success (width := 2)
        (sail_plain_ram_payload ram pc W2)) (s, ram) tb.
Proof.
  intros pc Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp.
  destruct (mod4_two_low_bits pc Hrem4) as (Hrem2 & _).
  assert (Heff : exists te,
    sail_run (registers_and_ram_reads base size)
      (Sail.effectivePrivilege sail_fetch_access
        (ST.register_lookup sail_mstatus_reg s)
        (ST.register_lookup sail_priv_reg s))
      (s, ram) ST.Machine (s, ram) te).
  { rewrite Hpriv, effectivePrivilege_ifetch. eexists. constructor. }
  destruct Heff as [te He].
  destruct (translateAddr_machine_bare_runs base size s ram pc) as [tx Hx].
  assert (Hrem2w : Z.rem (bv_unsigned pc) (width_bytes_Z W2) = 0).
  { change (width_bytes_Z W2) with 2. exact Hrem2. }
  destruct (sail_mem_read_ifetch_bare_machine base size s ram pc W2 r
    Hrange Hrem2w Hclint Hsig Hhtif Hmatch Hexec Hpmp) as [tm Hm].
  destruct (sail_fetch_bytes2_from_read base size pc pc s s s s ram
    ST.Machine (ST.Physaddr pc) ST.PBMT_PMA (sail_plain_ram_payload ram pc W2)
    te tx tm He Hx Hm) as [tb Hb].
  exists tb. exact Hb.
Qed.

Theorem sail_fetch_halfword_bare_machine_physical base size s ram r (ilo : word16) :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  ram_half ram pc = ilo ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 ilo <> Z_to_bv 2 3 ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC ilo) (s, ram) tr.
Proof.
  intros pc Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp
    Hhalf Hc Hlo.
  destruct (mod4_two_low_bits pc Hrem4) as (_ & Hb0 & Hb1 & Halign).
  destruct (sail_fetch_bytes2_halfword_bare_machine_physical base size s ram r
    Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp) as [tb Hb].
  rewrite sail_plain_ram_payload_half in Hb.
  change (ram_half ram (sail_pc s) = ilo) in Hhalf.
  rewrite Hhalf in Hb.
  exact (sail_fetch_halfword_rvc_bare_machine base size s s ram ilo tb
    Hb0 Hb1 Halign Hc Hc Hlo Hb).
Qed.

(* ------------------------------------------------------------------ *)
(* Canonical C.NOP instance on the same real two-byte fetch path.       *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_c_nop_halfword_bare_machine base size s ram r :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  ram_half ram pc = c_nop_half ->
  sail_misa_c_enabled s ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC c_nop_half) (s, ram) tr.
Proof.
  intros pc Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp
    Hhalf Hc.
  assert (Hlo : bv_extract 0 2 c_nop_half <> Z_to_bv 2 3).
  { unfold c_nop_half. vm_compute. discriminate 1. }
  exact (sail_fetch_halfword_bare_machine_physical base size s ram r c_nop_half
    Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp Hhalf Hc Hlo).
Qed.

(* ------------------------------------------------------------------ *)
(* The same real fetch connected to the actual C.NOP decode.            *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_decode_c_nop_halfword_bare_machine base size s ram r :
  let pc := sail_pc s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  range_contains base size pc W2 = true ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  ram_half ram pc = c_nop_half ->
  sail_misa_c_enabled s ->
  exists trf trd,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC c_nop_half) (s, ram) trf /\
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode_compressed c_nop_half) (s, ram)
      (ST.C_NOP c_nop_imm) (s, ram) trd.
Proof.
  intros pc Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp
    Hhalf Hc.
  destruct (sail_fetch_c_nop_halfword_bare_machine base size s ram r
    Hpriv Hrange Hrem4 Hclint Hsig Hhtif Hmatch Hexec Hpmp Hhalf Hc)
    as [trf Hf].
  destruct (sail_decode_c_nop_runs reject_effects s c_nop_half c_nop_imm
    Hc rvc_fields_c_nop) as [trd Hd].
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ Hd) as Hd_ram.
  exists trf, trd. split; [exact Hf | exact Hd_ram].
Qed.
