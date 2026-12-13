(** * Generated W8 SIG write with a reserved first word or a failing second word *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintW8PlusFourStoreFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessWriteLoop ScalarAccessWriteAnnounce
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardSigStoreRouteFocused.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_sig_platform_write_pa_focused.

Theorem scalar_exact_board_translated_sig_platform_split_store_physical
    (source : word64) cs priv sys s written fault
    (first : Values.result bool (ST.physaddr * ST.ExceptionType)) :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  let high := bv_add_Z pa 4 in
  let err := (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt) in
  let data := scalar_store_payload W8 source in
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff high W4 AccStore = true ->
  (forall addr, addr = pa \/ addr = high ->
    exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr addr) 4)
      (s, mem) true (s, mem) trace) ->
  (exists trace, sail_run handle
    (Sail.mmio_write (ST.Physaddr pa) 4 (@scalar_write_chunk 8 4 data 0))
    (s, mem) first (written, mem) trace) ->
  (match first with
   | Values.Err first_fault => first_fault = err
   | Values.Ok value => value = true /\
       R_pmp cs written /\
       exists tnext_mmio tnext_write,
         sail_run handle (Sail.within_mmio_writable (ST.Physaddr high) 4)
           (written, mem) true (written, mem) tnext_mmio /\
         sail_run handle (Sail.mmio_write (ST.Physaddr high) 4 (@scalar_write_chunk 8 4 data 1))
           (written, mem) (Values.Err err) (written, mem) tnext_write
   end) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 data ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err err) (written, mem) twrite.
Proof.
  intros mem eff ps high err data Hregions Hpmp Hlegal Hallow Hafter Hwritable
    (tfirst & Hfirst) Hcontinue.
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa 8
    ltac:(lia) Hregions ltac:(lia)) as (tpma & Hsail_pma).
  assert (Hpma : pma_check_range cfg pa 8 AccStore false false = Some pma_mmio_attrs) by reflexivity.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccStore false false = Some pma_mmio_attrs) in Hpma.
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = false).
  { reflexivity. }
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ps (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (2, 4)).
  { vm_compute; reflexivity. }
  assert (Hperm : forall regs addr, R_pmp cs regs ->
    pmp_check (csr_pmp cs) eff addr W4 AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
      (regs, mem) None (regs, mem) trace).
  { intros regs addr Htable Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs regs (sys_ram sys)
      addr 4 eff AccStore Htable Hlegal ltac:(unfold bv_modulus; vm_compute; split; congruence))
      as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
      (regs, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W4 AccStore))
      (regs, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  destruct (Hperm s pa Hpmp Hallow) as (tp0 & Hp0).
  destruct (Hperm s (bv_add_Z pa 4) Hpmp Hafter) as (tp1 & Hp1).
  destruct (Hwritable pa (or_introl eq_refl)) as (tm0 & Hm0).
  destruct (Hwritable high (or_intror eq_refl)) as (tm1 & Hm1).
  assert (Hchunks : forall i, 0 <= i < 2 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 4)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr 4 (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr 4) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr.
    assert (i = 0 \/ i = 1) by lia. destruct H as [-> | ->].
    - change (0 * 4) with 0.
      rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
      exists tp0, tm0. exact (conj Hp0 Hm0).
    - change (1 * 4) with 4. rewrite sail_scalar_address_offset.
      exists tp1, tm1. exact (conj Hp1 Hm1). }
  destruct (sail_scalar_mmio_announce_from_chunks handle ltac:(intros T e [regs physical]; reflexivity)
    8 1 4 ps ST.PBMT_PMA pa (s, mem) _ _ Hpriority Hsplit Hchunks) as (tea & Hea).
  destruct (ScalarAccessBoardExactPmaClintW8PlusFourStoreFault.scalar_clint_w8_plus_four_checked_store_fault
    pa fault sys s written ps _ _ tp0 tm0 tfirst data first Hpriority Hsplit Hp0 Hm0 Hfirst)
    as (tw & Hwrite).
  { destruct first as [value | first_fault]; [|exact Hcontinue].
    destruct Hcontinue as (-> & Htable & tm & tw & Hmmio & Hdevice).
    destruct (Hperm written high Htable Hafter) as (tp & Hp).
    split; [reflexivity|]. exists tp, tm, tw. exact (conj Hp (conj Hmmio Hdevice)). }
  exists tea, (tw ++ []). split; [exact Hea|].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite |]. cbn beta iota zeta. constructor.
Qed.
