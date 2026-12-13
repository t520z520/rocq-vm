(** * Generic exact-board cold-reset compressed fetch phases *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SailBoardInputs IrqEquivTimerProfile IrqEquivUpdateFull JumpAlignment ClockBridge PCBridge BareFetch HartStateEquiv RamChunks
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  PmpAddressPreservation ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessExactBoardAlignedRvcSlot16Trace ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Definition reset_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_handle := sail_scalar_physical_effects reset_board.

(** For any compressed reset-PC halfword, expose both the source's actual
    successful RAM fetch and Sail's actual fetch phase. The Sail run is at the
    sampled reset state and leaves both state and memory unchanged. *)
Theorem scalar_exact_board_reset_compressed_fetch ram disk sectors half :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  ram_half ram (hart_pc h) = half ->
  is_compressed half = true ->
  fetch_instr_direct (board_to_platform_cfg reset_board 0) h
    [ram_read_txn ram RFetch (hart_pc h, W2)]
    (FetchOk 2 (BitOps.zext32 half) (decode16 half) (hart_tlb h)
      (icache_insert_half (hart_icache h) (hart_pc h) half)) /\
  bus_txns_step (ram_bus_step (vb_ram_base reset_board) (vb_ram_size reset_board))
    [ram_read_txn ram RFetch (hart_pc h, W2)] ram ram /\
  exists trace,
    sail_run reset_handle (Sail.fetch tt) (sampled, mem)
      (ST.F_RVC half) (sampled, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros sys h s mem irq sampled Hhalf Hcompressed_bool.
  assert (Hcompressed : bv_extract 0 2 half <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcompressed_bool. rewrite Hlow in Hcompressed_bool.
    discriminate. }
  assert (Halign : bv_bit (hart_pc h) 0 = false) by reflexivity.
  assert (Hbare : translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false)
    by reflexivity.
  assert (Hperm : fetch_permission (board_to_platform_cfg reset_board 0)
      (hart_csr h) (hart_priv h) (hart_pc h)).
  { split; [reflexivity | discriminate]. }
  assert (Hsource : fetch_instr_direct (board_to_platform_cfg reset_board 0) h
      [ram_read_txn ram RFetch (hart_pc h, W2)]
      (FetchOk 2 (BitOps.zext32 half) (decode16 half) (hart_tlb h)
        (icache_insert_half (hart_icache h) (hart_pc h) half))).
  { rewrite <- Hhalf.
    change (fetch_instr_using translate_addr_direct (board_to_platform_cfg reset_board 0) h
      [ram_read_txn ram RFetch (hart_pc h, W2)]
      (FetchOk 2 (BitOps.zext32 (ram_half ram (hart_pc h)))
        (decode16 (ram_half ram (hart_pc h))) (hart_tlb h)
        (icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h))))).
    eapply Fetch_Compressed.
    - exact Halign.
    - eapply FetchHalf_BusOk with (txns := []) (pa := hart_pc h).
      + apply TransDirect_Bare. exact Hbare.
      + exact (proj1 Hperm).
      + exact (proj2 Hperm).
    - rewrite Hhalf. exact Hcompressed_bool. }
  assert (Hbus : bus_txns_step (ram_bus_step (vb_ram_base reset_board)
      (vb_ram_size reset_board))
      [ram_read_txn ram RFetch (hart_pc h, W2)] ram ram).
  { cbn [ram_read_txn]. econstructor.
    - apply Ram_Load. reflexivity.
    - constructor. }
  split; [exact Hsource |].
  split; [exact Hbus |].

  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hextent : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize)
    as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as ([ti Hupdate] & _ & _ & Hsampled & _ & Hcontrols & _ & Hmisa).
  assert (Hpc : hart_pc h = sail_pc sampled) by exact (R_hart_pc _ _ Hsampled).
  assert (Hpriv_sample : ST.register_lookup sail_priv_reg sampled = ST.Machine)
    by exact (R_hart_privilege _ _ Hsampled).
  assert (Hpaging : scalar_paging_registers (hart_csr h) PrivM sampled).
  { apply (scalar_paging_registers_from_hart h sampled PrivM Hsampled).
    - apply reset_hart_scalar_paging_profile.
    - apply reset_hart_satp_mode_legal. }
  assert (Halign4 : Z.rem (bv_unsigned (sail_pc sampled)) 4 = 0).
  { rewrite <- Hpc. exact scalar_board_reset_pc_aligned. }
  assert (HC : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. apply bv_eq. reflexivity. }
  assert (Hcompressed_sampled :
      bv_extract 0 2 (ram_half ram (sail_pc sampled)) <> Z_to_bv 2 3).
  { rewrite <- Hpc, Hhalf. exact Hcompressed. }
  destruct (sail_scalar_exact_board_aligned_bare_rvc_slot16_safe_run
    0x80000000 (hart_csr h) PrivM sampled (sys_rom sys) ram Hextent
    (R_hart_pmp _ _ Hsampled)
    ltac:(apply reset_hart_pmp_addresses_legal) Hpriv_sample Hpaging eq_refl
    Halign4 HC Hcompressed_sampled
    ltac:(rewrite <- Hpc; exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize))
    ltac:(rewrite <- Hpc; reflexivity)
    (scalar_exact_board_sv39_pma _ _ Hcontrols)
    (scalar_exact_board_sv39_htif _ _ Hcontrols))
    as (trace & Hfetch & Hsafe).
  rewrite <- Hpc, Hhalf in Hfetch.
  exists trace. split; assumption.
Qed.
