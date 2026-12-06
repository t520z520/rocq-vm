(** * Paged base-instruction fetch at the scalar physical board *)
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
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed.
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

(** Starting from genuine translation and memory runs permits the middle
    Sail state to carry an updated TLB, while the fetch reuses both traces. *)
Theorem sail_scalar_fetch_bytes4_from_read bcfg mem start addr s0 s1 s2
    pa pbmt (word : word32) tx tm :
  let handle := sail_scalar_physical_effects bcfg in
  let priv := ST.register_lookup sail_priv_reg s0 in
  sail_run handle (Sail.translateAddr (ST.Virtaddr addr) (ST.InstructionFetch tt) priv)
    (s0, mem) (Values.Ok (pa, pbmt, tt)) (s1, mem) tx ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv pa 4 false false false)
    (s1, mem) (Values.Ok word) (s2, mem) tm ->
  exists tr, sail_run handle (Sail.fetch_bytes start addr 4)
    (s0, mem) (ST.FetchBytes_Success (width := 4) word) (s2, mem) tr.
Proof.
  intros handle priv Htranslate Hread.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s0) priv)
    (s0, mem) priv (s0, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  eexists. unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Heff |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Htranslate |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta. rewrite autocast_refl. constructor.
Qed.

Theorem sail_scalar_fetch_aligned_base_from_bytes bcfg mem s s' (word : word32) tb :
  let handle := sail_scalar_physical_effects bcfg in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false ->
  sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Success (width := 4) word) (s', mem) tb ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) tr.
Proof.
  intros handle pc Hrem Hbase Hread.
  destruct (FetchWordAgreement.aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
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
Qed.

(** The same checked generated W4 physical read works after a paged
    translation at either ordinary privilege. *)
Theorem sail_scalar_mem_read4_ifetch_from_checks bcfg s rom ram pa pbmt priv info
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
  exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv a 4 false false false)
    (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) tr.
Proof.
  intros mem handle a Hrange Hpma Hsplit Hpmp Hmmio.
  pose proof (sail_read_plain_ram_exact (vb_ram_base bcfg) (vb_ram_size bcfg)
    PlainFetch pa W4 s ram Hrange) as Hread.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hread) as Hread_board.
  assert (Hchecked : exists tr, sail_run handle
    (Sail.checked_mem_read (ST.InstructionFetch tt) pbmt priv a 4 false false false false)
    (s, mem) (Values.Ok (sail_plain_ram_payload ram pa W4, tt)) (s, mem) tr).
  { unfold a in *. eexists. unfold Sail.checked_mem_read.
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
    rewrite ?sail_update_full32. constructor. }
  destruct Hchecked as [tr Hchecked].
  rewrite sail_plain_ram_payload_ram_word32 in Hchecked.
  eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hchecked |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - constructor.
Qed.

Local Lemma scalar_fetch_aligned_bit0 (pc : vaddr) :
  Z.rem (bv_unsigned pc) 4 = 0 -> bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

(** The source reads the low and high halfwords separately. Both their
    physical addresses and their page-table transaction lists are kept. *)
Local Lemma scalar_source_fetch32_ram translate bcfg cfg h ram pa tlb1 tlb2 pte1 pte2 :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let pa_hi := bv_add_Z pa 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let ic1 := icache_insert_half (hart_icache h) pa (ram_half ram pa) in
  let ic2 := icache_insert_half ic1 pa_hi (ram_half ram pa_hi) in
  let txs := (pte1 ++ [ram_read_txn ram RFetch (pa, W2)]) ++
    (pte2 ++ [ram_read_txn ram RFetch (pa_hi, W2)]) in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3 ->
  translate cfg cs (hart_tlb h) priv AccFetch pc pte1 (TransOk pa tlb1) ->
  translate cfg cs tlb1 priv AccFetch hi pte2 (TransOk pa_hi tlb2) ->
  fetch_permission cfg cs priv pa ->
  fetch_permission cfg cs priv pa_hi ->
  range_contains base size pa W2 = true ->
  range_contains base size pa_hi W2 = true ->
  bus_txns_step (ram_bus_step base size) pte1 ram ram ->
  bus_txns_step (ram_bus_step base size) pte2 ram ram ->
  fetch_instr_using translate cfg h txs
    (FetchOk 4 (ram_word32 ram pa) (decode32 (ram_word32 ram pa)) tlb2 ic2) /\
  bus_txns_step (ram_bus_step base size) txs ram ram.
Proof.
  intros pc hi pa_hi cs priv base size ic1 ic2 txs Hrem Hbase Hlo Hhi
    [Hpmp1 Hpma1] [Hpmp2 Hpma2] Hrange1 Hrange2 Hpte1 Hpte2.
  split.
  - unfold txs, ram_word32, ic2.
    eapply Fetch_32Ok with (tlb1 := tlb1) (ic1 := ic1)
      (txns1 := pte1 ++ [ram_read_txn ram RFetch (pa, W2)])
      (txns2 := pte2 ++ [ram_read_txn ram RFetch (pa_hi, W2)])
      (lo := ram_half ram pa) (hi := ram_half ram pa_hi).
    + exact (scalar_fetch_aligned_bit0 pc Hrem).
    + unfold ic1, ram_half, ram_read_txn.
      eapply FetchHalf_BusOk with (txns := pte1) (pa := pa).
      * exact Hlo.
      * exact Hpmp1.
      * exact Hpma1.
    + now apply ram_word32_not_compressed.
    + unfold ram_half, ram_read_txn.
      eapply FetchHalf_BusOk with (txns := pte2) (pa := pa_hi).
      * exact Hhi.
      * exact Hpmp2.
      * exact Hpma2.
  - unfold txs. eapply bus_txns_step_append.
    + eapply bus_txns_step_append; [exact Hpte1 |].
      cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
    + eapply bus_txns_step_append; [exact Hpte2 |].
      cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
Qed.

(** An aligned base instruction fits in one virtual page. A successful
    word-sized Sail fetch agrees with the two source halfword reads at
    this page's corresponding physical address. *)
Theorem scalar_paged_fetch32_agrees translate bcfg cfg h s s' rom ram pa tlb1 tlb2
    pte1 pte2 pbmt t_translate t_read :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let pa_hi := bv_add_Z pa 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let word := ram_word32 ram pa in
  let ic1 := icache_insert_half (hart_icache h) pa (ram_half ram pa) in
  let ic2 := icache_insert_half ic1 pa_hi (ram_half ram pa_hi) in
  let txs := (pte1 ++ [ram_read_txn ram RFetch (pa, W2)]) ++
    (pte2 ++ [ram_read_txn ram RFetch (pa_hi, W2)]) in
  sail_pc s = pc ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  translate cfg cs (hart_tlb h) priv AccFetch pc pte1 (TransOk pa tlb1) ->
  translate cfg cs tlb1 priv AccFetch hi pte2 (TransOk pa_hi tlb2) ->
  fetch_permission cfg cs priv pa ->
  fetch_permission cfg cs priv pa_hi ->
  range_contains base size pa W2 = true ->
  range_contains base size pa_hi W2 = true ->
  bus_txns_step (ram_bus_step base size) pte1 ram ram ->
  bus_txns_step (ram_bus_step base size) pte2 ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, pbmt, tt)) (s', mem) t_translate ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt (pmp_sail_priv priv)
    (ST.Physaddr pa) 4 false false false)
    (s', mem) (Values.Ok word) (s', mem) t_read ->
  fetch_instr_using translate cfg h txs (FetchOk 4 word (decode32 word) tlb2 ic2) /\
  bus_txns_step (ram_bus_step base size) txs ram ram /\
  exists bytes_trace fetch_trace,
    sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
      (ST.FetchBytes_Success (width := 4) word) (s', mem) bytes_trace /\
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base word) (s', mem) fetch_trace.
Proof.
  intros pc hi pa_hi cs priv mem handle base size word ic1 ic2 txs
    Hpc Hpriv Hrem Hbase Hlow Hhigh Hperm1 Hperm2 Hrange1 Hrange2 Hpte1 Hpte2 Htranslate Hread.
  destruct (scalar_source_fetch32_ram translate bcfg cfg h ram pa tlb1 tlb2 pte1 pte2
    Hrem Hbase Hlow Hhigh Hperm1 Hperm2 Hrange1 Hrange2 Hpte1 Hpte2) as [Hfetch Hbus].
  split; [exact Hfetch | split; [exact Hbus |]].
  rewrite <- Hpriv in Htranslate, Hread.
  destruct (sail_scalar_fetch_bytes4_from_read bcfg mem pc pc s s' s'
    (ST.Physaddr pa) pbmt word t_translate t_read Htranslate Hread) as [tbytes Hbytes].
  assert (Hrvc : Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false).
  { unfold word. rewrite <- sf_sail_word_agrees. now apply sail_isRVC_ram_word_base. }
  pose proof Hbytes as Hbytes_pc. rewrite <- Hpc in Hbytes_pc, Hrem.
  destruct (sail_scalar_fetch_aligned_base_from_bytes bcfg mem s s' word tbytes
    Hrem Hrvc Hbytes_pc) as [tfetch Hsail].
  exists tbytes, tfetch. split; [exact Hbytes | exact Hsail].
Qed.
