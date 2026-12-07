(** * Generated W8 MSIP[0] read and exact source device transaction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  BoardMmioTrace ClintEquiv_Profile ScalarAccessBoardMsipRoute
  ScalarAccessTranslatedRamRead ScalarAccessBoardClintCheckedRead.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_clint_msip0_w8_value st : word64 :=
  bool_to_bv 64 (clint_get_msip st 0).

Definition scalar_clint_msip0_w8_load_txn st : BusTxn :=
  (BusLoad scalar_board_msip0_write_pa W8 RData, BusOk (scalar_clint_msip0_w8_value st)).

Theorem scalar_sail_board_msip0_w8_within_mmio_readable board s mem :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.within_mmio_readable (ST.Physaddr scalar_board_msip0_write_pa) 8)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart.
  destruct (ScalarAccessBoardMsipRoute.scalar_sail_msip0_within_clint_w8 s Hhart)
    as (trace & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  exists (trace ++ []). unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hphysical|].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_board_clint_msip0_w8_read ram_size sys s :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let st := sys_clint sys in
  let txn := scalar_clint_msip0_w8_load_txn st in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr scalar_board_msip0_write_pa) 8)
      (s, mem) (Values.Ok (scalar_clint_msip0_w8_value st)) (s, mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros board mem st txn Hhart Hclint.
  destruct (sail_clint_msip_w8_load_agrees reject_effects st s Hhart
    (R_clint_msip st s Hclint)) as (tload & Hload & Htransaction).
  destruct (ScalarAccessBoardMsipRoute.scalar_sail_msip0_within_clint_w8 s Hhart)
    as (twithin & Hwithin).
  assert (Hread : sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr scalar_board_msip0_write_pa) 8)
    s (Values.Ok (scalar_clint_msip0_w8_value st)) s (twithin ++ tload)).
  { unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin|]. cbn beta iota zeta. exact Hload. }
  exists (twithin ++ tload). split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread).
  - split.
    + assert (Hreconstruct : BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) = sys)
        by (destruct sys; reflexivity).
      assert (Hroute : bus_route_step board (MasterHart 0) (fst txn) sys (snd txn)
        (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
          (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))).
      { eapply (@Route_CLINT board (MasterHart 0) (fst txn) sys (snd txn) (sys_clint sys)).
        - unfold txn, board, req_in_range, scalar_clint_msip0_w8_load_txn,
            scalar_board_msip0_write_pa, sail_rva20s64_board_config.
          vm_compute. reflexivity.
        - unfold board, sail_rva20s64_board_config.
          cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
          exact Htransaction. }
      now rewrite Hreconstruct in Hroute.
    + assert (Hdevice : board_device_request board (fst txn) = true).
      { unfold txn, board, board_device_request, req_in_sail_sig_range, req_in_range,
          scalar_clint_msip0_w8_load_txn, scalar_board_msip0_write_pa,
          sail_rva20s64_board_config.
        vm_compute. reflexivity. }
      unfold txn, scalar_clint_msip0_w8_load_txn in Hdevice |- *.
      cbn [board_mmio_trace flat_map board_mmio_transaction fst snd] in *.
      rewrite Hdevice. reflexivity.
Qed.

Theorem sail_board_clint_msip0_w8_translate_and_read_value ram_size sys s priv
    ttranslate info tpma tpmp :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let pa := scalar_board_msip0_write_pa in
  let data := scalar_clint_msip0_w8_value (sys_clint sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pa) (ST.Load ST.Data) priv)
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  exists trace, sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr pa) 8 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, data)) (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros board handle mem pa data Hhart Hclint Htranslate Hpma Hpmp.
  destruct (scalar_sail_board_msip0_w8_within_mmio_readable board s mem Hhart)
    as (tmmio & Hmmio).
  destruct (scalar_sail_board_clint_msip0_w8_read ram_size sys s Hhart Hclint)
    as (tread & Hread & _ & _).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true).
  { reflexivity. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8)).
  { apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
    reflexivity. }
  destruct (sail_checked_mem_read_clint_w8_success handle ltac:(intros T e [regs physical]; reflexivity)
    pa priv ST.PBMT_PMA (s, mem) info data tpma tpmp tmmio tread
    Halign Hpma Hsplit Hpmp Hmmio Hread) as (tchecked & Hchecked).
  pose proof (sail_mem_read_from_checked_scalar handle pa 8 priv ST.PBMT_PMA
    (s, mem) data tchecked Hchecked) as Hread'.
  exists (tchecked ++ [])%list. unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttranslate) (tr2 := (tchecked ++ [])%list);
    [exact Htranslate|].
  cbn beta iota zeta. cbn [ST.AccessInfo_eff_privilege].
  eapply sail_run_bind with (tr1 := tchecked) (tr2 := []); [exact Hread'|constructor].
Qed.
