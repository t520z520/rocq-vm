(** * Generated interrupt update from the scalar board's sampled inputs *)
From Stdlib Require Import ZArith NArith Lia Bool.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge XRegBridge
  HartStateEquiv SailIrqUpdate IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  IrqEquivSelect IrqEquivMipWord IrqEquivSourceMipBridge IrqEquivMtiComposition
  PrivEquiv_MretSret PrivEquiv_MretSretMacro PmpEquivTor MacroSchedule
  ClintEquiv_Profile ClintEquiv_Inputs SigEquiv SailBoardInputs SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition ScalarAccessSampledNoIrq.

Open Scope Z_scope.

(** These raw bits encode software state through the hardware update.
    When STCE is clear, the CSR relation includes the retained STIP sample. *)
Record scalar_mip_software_frame (cs : CsrState) (s : ST.regstate) : Prop := {
  smsf_ssip : bv_bit (sail_mip_raw s) 1 = bv_bit (csr_mip_sw cs) 1;
  smsf_seip : bv_bit (sail_mip_raw s) 9 = bv_bit (csr_mip_sw cs) 9;
  smsf_stip : sstc_enabled cs = false ->
    bv_bit (sail_mip_raw s) 5 = bv_bit (csr_mip_sw cs) 5;
  smsf_meip : bv_bit (sail_mip_raw s) 11 = false;
  smsf_supported : six_irq_mask (sail_mip_raw s)
}.

Record scalar_irq_device_inputs (irqs : IrqLines) (mtime : word64) (s : ST.regstate) : Prop := {
  sidi_mtime : mtime = ST.register_lookup r_mtime s;
  sidi_msip : irq_msip irqs =
    (bv_bit (access_vec_dec (ST.register_lookup r_msip s) 0) 0 ||
     bv_bit (ST.register_lookup r_sig_msip s) 0);
  sidi_mtip : irq_mtip irqs =
    Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s) (ST.register_lookup r_mtime s);
  sidi_meip : bv_bit (ST.register_lookup r_sig_meip s) 0 = irq_meip irqs;
  sidi_seip : bv_bit (ST.register_lookup r_sig_seip s) 0 = irq_seip irqs;
  sidi_ssip : bv_bit (ST.register_lookup r_sig_ssip s) 0 = irq_ssip irqs
}.

Lemma scalar_board_irq_device_inputs ram_size sys step_no exit_wait s :
  R_sail_board_devices sys s ->
  let i := sail_board_macro_input ram_size sys step_no exit_wait in
  scalar_irq_device_inputs (input_hart_irqs i) (input_mtime i) s.
Proof.
  intros [Hclint [Hsig_msi [Hsig_mei [Hsig_sei Hsig_ssi]]]] i.
  destruct (clint_hart_zero_step_inputs (sys_clint sys) s false false exit_wait Hclint)
    as [Htime Hmtip Hmsip].
  constructor.
  - exact Htime.
  - change ((clint_get_msip (sys_clint sys) 0 || sail_sig_msip (sys_sig sys)) =
      (bv_bit (access_vec_dec (ST.register_lookup r_msip s) 0) 0 ||
       bv_bit (ST.register_lookup r_sig_msip s) 0)).
    change (access_vec_dec (ST.register_lookup r_msip s) 0 =
      bool_to_bv 1 (clint_get_msip (sys_clint sys) 0)) in Hmsip.
    change (ST.register_lookup r_sig_msip s = bool_to_bv 1 (sail_sig_msip (sys_sig sys))) in Hsig_msi.
    now rewrite Hmsip, Hsig_msi, !bv_bit_bool_to_bv.
  - exact Hmtip.
  - change (bv_bit (ST.register_lookup r_sig_meip s) 0 = sail_sig_meip (sys_sig sys)).
    change (ST.register_lookup r_sig_meip s = bool_to_bv 1 (sail_sig_meip (sys_sig sys))) in Hsig_mei.
    now rewrite Hsig_mei, bv_bit_bool_to_bv.
  - change (bv_bit (ST.register_lookup r_sig_seip s) 0 = sail_sig_seip (sys_sig sys)).
    change (ST.register_lookup r_sig_seip s = bool_to_bv 1 (sail_sig_seip (sys_sig sys))) in Hsig_sei.
    now rewrite Hsig_sei, bv_bit_bool_to_bv.
  - change (bv_bit (ST.register_lookup r_sig_ssip s) 0 = sail_sig_ssip (sys_sig sys)).
    change (ST.register_lookup r_sig_ssip s = bool_to_bv 1 (sail_sig_ssip (sys_sig sys))) in Hsig_ssi.
    now rewrite Hsig_ssi, bv_bit_bool_to_bv.
Qed.

Local Ltac scalar_mip_update_slice i :=
  unfold update_subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl;
  apply (update_slice_1_eq_bv_set_bit _ i _); lia.

Local Lemma scalar_mip_set3 (m : mword 64) (v : mword 1) :
  update_subrange_vec_dec m 3 3 v = bv_set_bit m 3 (eq_vec v ('b"1")).
Proof. scalar_mip_update_slice 3%N. Qed.

Local Lemma scalar_mip_set5 (m : mword 64) (v : mword 1) :
  update_subrange_vec_dec m 5 5 v = bv_set_bit m 5 (eq_vec v ('b"1")).
Proof. scalar_mip_update_slice 5%N. Qed.

Local Lemma scalar_mip_set7 (m : mword 64) (v : mword 1) :
  update_subrange_vec_dec m 7 7 v = bv_set_bit m 7 (eq_vec v ('b"1")).
Proof. scalar_mip_update_slice 7%N. Qed.

Local Lemma scalar_mip_one_eq (b : mword 1) :
  eq_vec b ('b"1") = bv_bit b 0.
Proof.
  assert (Hb : b = bool_to_bv 1 (bv_bit b 0)).
  { apply bv1_eq_of_bit. now rewrite bv_bit_bool_to_bv. }
  rewrite Hb at 1. destruct (bv_bit b 0); vm_compute; reflexivity.
Qed.

Local Lemma scalar_mip_or_one (a b : mword 1) :
  bv_bit (or_vec a b) 0 = (bv_bit a 0 || bv_bit b 0).
Proof.
  assert (Ha : a = bool_to_bv 1 (bv_bit a 0)) by
    (apply bv1_eq_of_bit; now rewrite bv_bit_bool_to_bv).
  assert (Hb : b = bool_to_bv 1 (bv_bit b 0)) by
    (apply bv1_eq_of_bit; now rewrite bv_bit_bool_to_bv).
  rewrite Ha, Hb at 1. destruct (bv_bit a 0), (bv_bit b 0); vm_compute; reflexivity.
Qed.

Local Lemma scalar_mip_bool_eq b :
  eq_vec (Sail.bool_to_bit b) ('b"1") = b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Local Definition scalar_mip_raw_written s :=
  let msi := bv_set_bit (sail_mip_raw s) 3
    (bv_bit (access_vec_dec (ST.register_lookup r_msip s) 0) 0 ||
     bv_bit (ST.register_lookup r_sig_msip s) 0) in
  let timers := bv_set_bit msi 7
    (Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s) (ST.register_lookup r_mtime s)) in
  if sail_mip_stce s then bv_set_bit timers 5
    (Sail.zopz0zIzJ_u (ST.register_lookup r_stimecmp s) (ST.register_lookup r_mtime s))
  else timers.

Local Lemma scalar_mip_updated_raw s :
  sail_mip_raw (sail_mip_before_callback s) =
    sail_supported_mask (scalar_mip_raw_written s).
Proof.
  unfold sail_mip_raw at 1. unfold sail_mip_before_callback, mip_timer_bits.
  rewrite register_lookup_set_same. cbn beta zeta.
  unfold scalar_mip_raw_written.
  rewrite scalar_mip_set3, scalar_mip_set7, scalar_mip_bool_eq.
  rewrite scalar_mip_one_eq, scalar_mip_or_one.
  destruct (sail_mip_stce s); [rewrite scalar_mip_set5, scalar_mip_bool_eq |]; reflexivity.
Qed.

Local Lemma scalar_mip_update_lookup r s :
  ST.register_beq r r_mip = false ->
  ST.register_lookup r (sail_mip_before_callback s) = ST.register_lookup r s.
Proof. unfold sail_mip_before_callback. apply register_lookup_set_other. Qed.

Local Lemma scalar_mip_stce_agrees h s :
  R_hart h s -> sail_mip_stce s = sstc_enabled (hart_csr h).
Proof.
  intro Hrelated.
  pose proof (R_me_menvcfg _ _ (R_hart_machine_extra_csrs h s Hrelated)) as Henv.
  unfold sail_mip_stce, sstc_enabled.
  change (ST.register_lookup r_menvcfg s = csr_menvcfg (hart_csr h)) in Henv.
  rewrite Henv. unfold Sail._get_MEnvcfg_STCE. mword1_bit_eq_vec 63%N.
Qed.

Local Ltac scalar_mip_updated_bit s :=
  rewrite scalar_mip_updated_raw, sail_supported_mask_bit_preserved by (vm_compute; reflexivity);
  unfold scalar_mip_raw_written; cbn beta zeta;
  let Hstce := fresh "Hcurrent_stce" in destruct (sail_mip_stce s) eqn:Hstce;
  repeat rewrite bv_bit_bv_set_bit by lia;
  cbn [N.eqb Pos.eqb].

Theorem scalar_mip_update_establishes_inputs h s irqs mtime :
  R_hart h s ->
  scalar_irq_device_inputs irqs mtime s ->
  scalar_mip_software_frame (hart_csr h) s ->
  let updated := sail_mip_before_callback s in
  R_hart h updated /\
  source_sail_mip_boundary (hart_csr h) irqs mtime updated /\
  six_irq_mask (sail_mip_raw updated).
Proof.
  intros Hrelated [Htime Hmsip Hmtip Hmeip Hseip Hssip] [Hraw1 Hraw9 Hraw5 Hraw11 Hsix] updated.
  pose proof (scalar_mip_stce_agrees h s Hrelated) as Hstce.
  pose proof (R_sc_stimecmp _ _ (R_hart_supervisor_csrs h s Hrelated)) as Hstimecmp.
  change (ST.register_lookup r_stimecmp s = csr_stimecmp (hart_csr h)) in Hstimecmp.
  split.
  { unfold updated, sail_mip_before_callback. now apply R_hart_set_mip. }
  split.
  - subst updated. constructor.
    + unfold sail_mip_stce. now rewrite scalar_mip_update_lookup by reflexivity.
    + now rewrite scalar_mip_update_lookup by reflexivity.
    + rewrite scalar_mip_update_lookup by reflexivity. symmetry. exact Hstimecmp.
    + rewrite !scalar_mip_update_lookup by reflexivity. rewrite Hstimecmp, <- Htime.
      unfold Sail.zopz0zIzJ_u. rewrite !sail_uint_unsigned. symmetry. apply bool_decide_Zle.
    + now rewrite !scalar_mip_update_lookup by reflexivity.
    + now rewrite !scalar_mip_update_lookup by reflexivity.
    + scalar_mip_updated_bit s; exact Hraw1.
    + scalar_mip_updated_bit s; exact Hraw9.
    + rewrite !scalar_mip_update_lookup by reflexivity.
      rewrite <- Hstce. scalar_mip_updated_bit s;
        [reflexivity | apply Hraw5; now rewrite <- Hstce].
    + scalar_mip_updated_bit s; symmetry; exact Hmsip.
    + scalar_mip_updated_bit s; symmetry; exact Hmtip.
    + scalar_mip_updated_bit s; exact Hraw11.
    + now rewrite scalar_mip_update_lookup by reflexivity.
    + now rewrite scalar_mip_update_lookup by reflexivity.
    + now rewrite scalar_mip_update_lookup by reflexivity.
  - subst updated. rewrite scalar_mip_updated_raw. apply sail_supported_mip_preserves_six_irqs.
    intros k H1 H3 H5 H7 H9 H11.
    destruct (N.lt_ge_cases k 64) as [Hk|Hk].
    + unfold scalar_mip_raw_written; cbn beta zeta.
      destruct (sail_mip_stce s);
        rewrite !bv_set_bit_other64 by lia;
        apply Hsix; assumption.
    + unfold bv_bit.
      pose proof (bv_unsigned_in_range 64 (scalar_mip_raw_written s)) as Hrange.
      change (0 <= bv_unsigned (scalar_mip_raw_written s) < 2 ^ 64) in Hrange.
      rewrite <- (Z.mod_small _ _ Hrange).
      apply Z.mod_pow2_bits_high. lia.
Qed.

Theorem sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem :
  let cfg := sail_rva20s64_board_config ram_size in
  let i := sail_board_macro_input ram_size sys step_no exit_wait in
  let updated := sail_mip_before_callback s in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s)) ('b"1") = true ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame (hart_csr h) s ->
  exists tr,
    sail_run (sail_scalar_physical_effects cfg) (Sail.update_mip tt) (s, mem) tt (updated, mem) tr /\
    R_hart h updated /\
    source_sail_mip_boundary (hart_csr h) (input_hart_irqs i) (input_mtime i) updated /\
    six_irq_mask (sail_mip_raw updated).
Proof.
  intros cfg i updated Hrelated HS Hdevices Hsoftware.
  destruct (sail_update_mip_with_signals reject_effects s HS) as [tr Hrun].
  exists tr. split.
  - now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - apply scalar_mip_update_establishes_inputs; [exact Hrelated | | exact Hsoftware].
    now apply (scalar_board_irq_device_inputs ram_size sys step_no exit_wait).
Qed.

Lemma scalar_update_mip_preserves_board_devices sys s :
  R_sail_board_devices sys s -> R_sail_board_devices sys (sail_mip_before_callback s).
Proof.
  intros [[Hmsip Hcmp Htime] Hsignals]. constructor.
  - constructor; now rewrite scalar_mip_update_lookup by reflexivity.
  - unfold R_sail_sig in *.
    now rewrite !scalar_mip_update_lookup by reflexivity.
Qed.

Theorem sail_scalar_update_mip_and_sampled_dispatch_none ram_size sys step_no exit_wait h s mem :
  let cfg := sail_rva20s64_board_config ram_size in
  let i := sail_board_macro_input ram_size sys step_no exit_wait in
  let updated := sail_mip_before_callback s in
  let sampled := sample_retirement_state updated in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s)) ('b"1") = true ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame (hart_csr h) s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (input_hart_irqs i) (input_mtime i) = None ->
  exists update_trace dispatch_trace,
    sail_run (sail_scalar_physical_effects cfg) (Sail.update_mip tt)
      (s, mem) tt (updated, mem) update_trace /\
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) dispatch_trace /\
    R_hart h sampled.
Proof.
  intros cfg i updated sampled Hrelated HS Hdevices Hsoftware Hselect.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait
    h s mem Hrelated HS Hdevices Hsoftware) as (tu & Hupdate & Harch & Hboundary & Hmask).
  assert (HS' : @eq_vec 1
    (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa updated)) ('b"1") = true).
  { unfold updated. now rewrite scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none cfg h updated mem (input_hart_irqs i)
    (input_mtime i) Harch HS' Hboundary Hmask Hselect) as [td Hdispatch].
  exists tu, td. split; [exact Hupdate|]. split; [exact Hdispatch|].
  unfold sampled. now apply R_hart_sample_retirement.
Qed.
