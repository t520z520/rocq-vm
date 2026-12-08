(** * Slot 16 event safety for a word-aligned machine fetch on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus
  SailScalarPhysicalBusEmbed SailRunDeterminism RamReadAdapter RamChunks
  HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessPmaRangeComposition ScalarFetchPma
  ScalarAccessFetchSlot16Trace ScalarAccessPmpSlot16Trace ScalarAccessPmpCheckSlot16Trace
  ScalarAccessPmpScan Sv39EquivPmpScan.

Local Existing Instance ST.Decidable_eq_Privilege.
Local Existing Instance ST.Decidable_eq_SATPMode.

From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpcfgFetchRegisterFrame.

Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_fetch_mmio_check_slot16_safe base size s ram (pa : mword 64) :
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + 4 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, ram) false (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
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
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id 4 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  eexists. split; [|shelve].
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
  Unshelve. repeat constructor.
Qed.

Local Lemma sail_fetch_pma_check_slot16_safe base size s ram priv (pa : mword 64) r :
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
      (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hrem Hmatch Hexec.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists. split; [|shelve].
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
    rewrite SailCheckedRamRead.uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
  Unshelve. repeat constructor.
Qed.


Local Lemma scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board cfg base size mem Hsize Hrel Hlegal Halign_pa Hrange Hpmp Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Hregions.
  cbn beta zeta in Hregions.
  assert (Hsource_pma : pma_check_access cfg pa W4 AccFetch false false <> None).
  { exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W4 Hsize) Hrange). }
  destruct (sail_scalar_fetch4_pma_exec cfg _ pa Hregions Hvalid Hsource_pma)
    as (region & Hregion & Hexec).
  rewrite <- Htable in Hregion.
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 4) by (change (34340864 < bv_unsigned pa + 4); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 4) by (change (201326624 < bv_unsigned pa + 4); lia).
  destruct (sail_fetch_pma_check_slot16_safe base size s ram (pmp_sail_priv priv)
    pa region Halign_pa Hregion Hexec) as (tpma & Hpma & Hsafe_pma).
  destruct (sail_fetch_mmio_check_slot16_safe base size s ram pa Hhtif Hclint Hsig)
    as (tmmio & Hmmio & Hsafe_mmio).
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hpma) as Hpma_board.
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hmmio) as Hmmio_board.
  assert (Hbytes : 0 <= 4 < bv_modulus 64)
    by (change (0 <= 4 < 18446744073709551616); lia).
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 4 priv AccFetch
    Hrel Hlegal Hbytes) as (tpmp & Hpmp_run).
  pose proof (sail_scalar_pmp_check_slot16_safe_trace board rom cs s ram pa 4 priv AccFetch
      _ _ _ Hrel Hlegal Hbytes Hpmp_run) as Hsafe_pmp.
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W4 AccFetch))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hpmp in Hpmp_run.
  eapply sail_scalar_mem_read4_ifetch_from_safe_checks with
    (info := {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
    (t_pma := tpma) (t_pmp := tpmp) (t_mmio := tmmio).
  - exact Hrange.
  - exact Hpma_board.
  - now apply sail_split_misaligned_aligned4.
  - exact Hpmp_run.
  - exact Hmmio_board.
  - exact Hsafe_pma.
  - exact Hsafe_pmp.
  - exact Hsafe_mmio.
Qed.

Local Lemma scalar_bare_senvcfg_slot16_safe s :
  exists v tr, sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    eqn:Hvirtual.
  all: eexists; eexists; split; [|shelve].
  all: do 4 (eapply SailRunNext; [reflexivity|]);
    rewrite Hvirtual; cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  - econstructor; [reflexivity|constructor].
  - constructor.
  Unshelve. all: repeat constructor.
Qed.

Local Lemma sail_scalar_translate_machine_fetch_slot16_safe board s mem va :
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) (ST.InstructionFetch tt) ST.Machine)
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  pose (access := ST.InstructionFetch tt : ST.MemoryAccessType ST.mem_payload).
  assert (Hshadow : Sail.is_shadow_stack_access access = ST.returnM false) by reflexivity.
  change (exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) access ST.Machine)
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr).
  assert (Hmode : sail_run (with_registers reject_effects) (Sail.satp_mode ST.Machine)
    s ST.Bare s []) by (rewrite satp_mode_machine; constructor).
  pose (priv := ST.Machine).
  assert (Hvuser : Instances.generic_eq priv ST.VirtualUser = false)
    by reflexivity.
  assert (Hvsup : Instances.generic_eq priv ST.VirtualSupervisor = false)
    by reflexivity.
  assert (Hukte : exists tr, sail_run (with_registers reject_effects)
      (Sail.is_svukte_qualified access priv ST.Bare) s false s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.is_svukte_qualified. rewrite Hvuser.
    change (ST.Defs.and_boolM (ST.returnM false) _) with (ST.returnM false).
    rewrite SailBareTranslate.bind_return. cbn beta iota.
    destruct (scalar_bare_senvcfg_slot16_safe s) as (v & t_read & Hread & Hsafe_read).
    eexists. split.
    - eapply sail_run_bind; [eapply sail_run_bind; [exact Hread|constructor]|].
      change (Instances.generic_neq ST.Bare ST.Bare) with false. constructor.
    - rewrite !app_nil_r. exact Hsafe_read. }
  destruct Hukte as (t_ukte & Hukte & Hsafe_ukte).
  assert (Hstage : sail_run (with_registers reject_effects)
      (Sail.translate_vs_stage (ST.Virtaddr va) access priv) s
      (Values.Ok (va, ST.PBMT_PMA, tt)) s []).
  { unfold Sail.translate_vs_stage. rewrite Hvsup, Hvuser. cbn [orb].
    eapply sail_run_bind with (tr1 := []) (tr2 := []);
      [eapply sail_run_bind with (tr1 := []) (tr2 := []); [exact Hmode|constructor]|].
    change (Instances.generic_eq ST.Bare ST.Bare) with true.
    cbn beta iota. cbn [Sail.bits_of_virtaddr]. rewrite zero_extend_64_id. constructor. }
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
      (Sail.translateAddr (ST.Virtaddr va) access priv) s
      (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.translateAddr. cbn beta zeta. rewrite Hvsup, Hvuser. cbn [orb].
    eexists. split; [|shelve]. eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
    cbn beta. rewrite Hshadow, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. rewrite mr_seq_return.
    unfold ST.Defs.and_boolM at 1.
    eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
    cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
    eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
    constructor.
    Unshelve. change (Forall scalar_pmp_slot16_event_safe (t_ukte ++ [])).
    now rewrite app_nil_r. }
  destruct Hrun as (tr & Hrun & Hsafe). exists tr. split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
  - exact Hsafe.
Qed.


Theorem sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) PrivM pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Halign Hbase Hrange Hpmp Htable Hhtif Hrun.
  destruct (sail_scalar_translate_machine_fetch_slot16_safe board s mem pc)
    as (tx & Htx & Hsafe_tx).
  destruct (scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pc PrivM
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s s s
    (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) tx tm
    ltac:(rewrite Hpriv; exact Htx) ltac:(rewrite Hpriv; exact Htm) Hsafe_tx Hsafe_tm)
    as (tb & Htb & Hsafe_tb).
  exact (sail_scalar_aligned_base_fetch_frame board mem s (ram_word32 ram pc) tb
    result final trace Halign Hbase Htb Hsafe_tb Hrun).
Qed.

Corollary sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) PrivM pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Halign Hbase Hrange Hpmp Htable Hhtif Hrun.
  exact (proj2 (sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace Hsize Hrel Hlegal Hpriv Halign Hbase Hrange
    Hpmp Htable Hhtif Hrun)).
Qed.
