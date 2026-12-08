(** * Slot 16 event safety for aligned base-instruction fetch from RAM *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PCBridge ClockBridge RamChunks PmpEquiv BareFetch FetchWordAgreement Bitfield
  SailFetchControl SailPlainRamRead SailByteAssembly SailCheckedRamRead
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailRunDeterminism
  ScalarAccessPmpSlot16Trace.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_fetch_bytes4_from_safe_read bcfg mem start addr s0 s1 s2
    pa pbmt (word : word32) tx tm :
  let handle := sail_scalar_physical_effects bcfg in
  let priv := ST.register_lookup sail_priv_reg s0 in
  sail_run handle (Sail.translateAddr (ST.Virtaddr addr) (ST.InstructionFetch tt) priv)
    (s0, mem) (Values.Ok (pa, pbmt, tt)) (s1, mem) tx ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv pa 4 false false false)
    (s1, mem) (Values.Ok word) (s2, mem) tm ->
  Forall scalar_pmp_slot16_event_safe tx ->
  Forall scalar_pmp_slot16_event_safe tm ->
  exists tr, sail_run handle (Sail.fetch_bytes start addr 4)
    (s0, mem) (ST.FetchBytes_Success (width := 4) word) (s2, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros handle priv Htranslate Hread Hsafe_tx Hsafe_tm.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s0) priv)
    (s0, mem) priv (s0, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  eexists. split.
  - unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
    rewrite mr_seq_return.
    scalar_fetch_one_reg. scalar_fetch_one_reg.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Heff |].
    cbn beta iota zeta.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Htranslate |].
    cbn beta iota zeta. rewrite mr_bind_return.
    cbn beta iota zeta.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
    cbn beta iota zeta. rewrite autocast_refl. constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_fetch_aligned_base_from_safe_bytes bcfg mem s s' (word : word32) tb :
  let handle := sail_scalar_physical_effects bcfg in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false ->
  sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Success (width := 4) word) (s', mem) tb ->
  Forall scalar_pmp_slot16_event_safe tb ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros handle pc Hrem Hbase Hread Hsafe_tb.
  destruct (FetchWordAgreement.aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists. split.
  - scalar_fetch_one_reg. scalar_fetch_one_reg.
    cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
    unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
    scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
    cbn beta iota zeta.
    scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return, mr_bind_returnm.
    cbn beta iota zeta.
    scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
    rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta.
    scalar_fetch_one_reg. scalar_fetch_one_reg.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
    cbn beta iota zeta.
    assert (Hrvc : sail_run handle (Sail.isRVC (@subrange_vec_dec 32 word 15 0))
      (s', mem) false (s', mem) []) by (rewrite Hbase; constructor).
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hrvc | constructor].
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_mem_read4_ifetch_from_safe_checks bcfg s rom ram pa pbmt priv info
    t_pma t_pmp t_mmio :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let a := ST.Physaddr pa in
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W4 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) pbmt priv a 4 false)
    (s, mem) (Values.Ok info) (s, mem) t_pma ->
  Sail.split_misaligned a 4 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle (Sail.pmpCheck a 4 (ST.InstructionFetch tt) priv)
    (s, mem) None (s, mem) t_pmp ->
  sail_run handle (Sail.within_mmio_readable a 4) (s, mem) false (s, mem) t_mmio ->
  Forall scalar_pmp_slot16_event_safe t_pma ->
  Forall scalar_pmp_slot16_event_safe t_pmp ->
  Forall scalar_pmp_slot16_event_safe t_mmio ->
  exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv a 4 false false false)
    (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros mem handle a Hrange Hpma Hsplit Hpmp Hmmio Hsafe_pma Hsafe_pmp Hsafe_mmio.
  pose proof (sail_read_plain_ram_exact (vb_ram_base bcfg) (vb_ram_size bcfg)
    PlainFetch pa W4 s ram Hrange) as Hread.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hread) as Hread_board.
  assert (Hchecked : exists tr, sail_run handle
    (Sail.checked_mem_read (ST.InstructionFetch tt) pbmt priv a 4 false false false false)
    (s, mem) (Values.Ok (sail_plain_ram_payload ram pa W4, tt)) (s, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold a in *. eexists. split.
    - unfold Sail.checked_mem_read.
      eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hpma |].
      cbn beta iota zeta. rewrite mr_bind_return.
      rewrite Hsplit, mr_lift_return, mr_bind_return.
      cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
      rewrite mr_lift_return, mr_bind_return.
      cbn beta iota zeta.
      cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
      rewrite SailCheckedRamRead.assert_true_returns, mr_lift_return, mr_bind_return.
      cbn [Sail.bits_of_physaddr].
      change (0 * 4) with 0. rewrite !SailCheckedRamRead.add_addr_zero.
      eapply run_lift_then_catch3; [scalar_fetch_reject_extra | exact Hpmp |].
      cbn beta iota zeta. rewrite mr_seq_return.
      eapply run_lift_then_catch3; [scalar_fetch_reject_extra | exact Hmmio |].
      cbn beta iota zeta.
      eapply SailCheckedRamRead.run_lift_then_catch4; [scalar_fetch_reject_extra | exact Hread_board |].
      cbn beta iota zeta.
      try rewrite !autocast_refl.
      rewrite !mr_bind_return. cbn beta iota zeta.
      rewrite ?sail_update_full32. constructor.
    - repeat first [apply Forall_app; split | assumption | constructor]. }
  destruct Hchecked as (tr & Hchecked & Hsafe_checked).
  rewrite sail_plain_ram_payload_ram_word32 in Hchecked.
  eexists. split.
  - unfold Sail.mem_read, Sail.mem_read_priv_meta.
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hchecked |].
      cbn [Sail.MemoryOpResult_drop_meta]. constructor.
    + constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.


Theorem sail_scalar_fetch_aligned_word_slot16_safe_trace board mem s translated fetched word
    pa pbmt tx tm result final trace :
  let effects := sail_scalar_physical_effects board in
  let pc := sail_pc s in
  let priv := ST.register_lookup sail_priv_reg s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false ->
  sail_run effects (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) priv)
    (s, mem) (Values.Ok (pa, pbmt, tt)) (translated, mem) tx ->
  sail_run effects (Sail.mem_read (ST.InstructionFetch tt) pbmt priv pa 4 false false false)
    (translated, mem) (Values.Ok word) (fetched, mem) tm ->
  Forall scalar_pmp_slot16_event_safe tx ->
  Forall scalar_pmp_slot16_event_safe tm ->
  sail_run effects (Sail.fetch tt) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects pc priv Halign Hbase Htranslate Hread Hsafe_tx Hsafe_tm Hrun.
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s translated fetched
    pa pbmt word tx tm Htranslate Hread Hsafe_tx Hsafe_tm) as (tb & Hbytes & Hsafe_tb).
  destruct (sail_scalar_fetch_aligned_base_from_safe_bytes board mem s fetched word tb
    Halign Hbase Hbytes Hsafe_tb) as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  exact Hsafe.
Qed.
