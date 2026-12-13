(** * The fixed encoded SC.D Bare RAM board round for both outcomes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement BareFetch RamChunks
  HartStateEquiv MachineRegisterEquiv ClockBridge IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardScalarSetup
  ScalarAccessBoardScRamPolicy ScalarAccessBoardScSuccessMacro ScalarAccessBoardScFixedFromRam
  ScalarAccessScFixedDecode ScalarAccessBoardBareScMiss ScalarAccessBoardBareScMatch
  ScalarAccessBoardScRamSuccess ScalarAccessScSetup
  ScalarAccessPmaRangeComposition PmpEquiv ScalarAccessBoardAtomicRamPolicy
  ScalarAccessBoardAtomicGeometry ScalarAccessPointerMask ScalarPagingProfilePreservation
  ScalarAccessPaging SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan LrScEquiv
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead
  ScalarAccessBoardScFixedMacro ScalarAccessBoardScSuccessFixedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_sc_fixed_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let rs1 := Z_to_bv 5 10 in
  let rs2 := Z_to_bv 5 11 in
  let rd := Z_to_bv 5 12 in
  let pa := read_xreg h rs1 in
  let matched := reservation_matches cfg (hart_reservation h) pa in
  let value := sail_sc_result_value matched in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let payload := read_xreg h rs2 in
  let txns := fetch_bus ++
    (if matched then [(BusStore pa W8 payload, BusOk (Z_to_bv 64 0))] else []) in
  let ram_final := if matched then mem_write_bytes ram pa (word_to_le_bytes W8 payload) else ram in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let next := set_sbuf (retire_to (write_xreg (set_reservation h_read None) rd value)
    (bv_add_Z pc 4)) [] in
  let sys' := scalar_source_board_tick (scalar_source_board next sys ram_final) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  R_sail_reservation (hart_reservation h) s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = false ->
  translation_active cs eff = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  ram_word32 ram pc = scalar_sc_d_x10_x11_x12 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) next ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    R_scalar_board_boundary sys' next final /\
    R_sail_reservation (hart_reservation next) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv eff pc hi rs1 rs2 rd pa
    matched value ic fetch_bus payload txns ram_final mem_final h_read next sys'
    Hsize Hboundary Hres HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm
    Hlegal Hbare_fetch Hbare_store Halign_pc Hraw Hrange_pc Hpmp_pc Halign Hrange Hpmp Hcy Hir.
  unfold matched in *. destruct (reservation_matches cfg (hart_reservation h) pa) eqn:Hmatch.
  - exact (scalar_sail_board_bare_sc_success_fixed_macro ram_size sys h s step_no
      Hsize Hboundary Hres HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hbare_fetch
      Hbare_store Halign_pc Hraw Hrange_pc Hpmp_pc Halign Hrange Hpmp Hmatch Hcy Hir).
  - unfold txns. rewrite app_nil_r.
    exact (scalar_sail_board_bare_sc_miss_fixed_macro ram_size sys h s step_no
      Hsize Hboundary Hres HS Hwait Hnone Hprofile Hsatp Hstatus Hpmm Hlegal Hbare_fetch
      Hbare_store Halign_pc Hraw Hrange_pc Hpmp_pc Halign Hrange Hpmp Hmatch Hcy Hir).
Qed.
