(** * The fixed encoded LR.D executes from Bare RAM through the full board round *)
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
  ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrMacro ScalarAccessBoardLrFixedFromRam
  ScalarAccessLrFixedDecode ScalarAccessBoardBareLrPrepared ScalarAccessBoardAtomicRamPolicy
  ScalarAccessBoardAtomicGeometry ScalarAccessPointerMask ScalarPagingProfilePreservation
  ScalarAccessPaging SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan LrScEquiv
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_lr_fixed_macro `{FloatOps} ram_size sys h s step_no :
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
  let eff := effective_priv cs priv AccLoad in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let rs1 := Z_to_bv 5 10 in
  let rd := Z_to_bv 5 12 in
  let pa := read_xreg h rs1 in
  let value := scalar_sail_lr_ram_read_value ram pa in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let txns := fetch_bus ++ [(BusLoad pa W8 RData, BusOk value)] in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let next := set_sbuf (retire_to (write_xreg (set_reservation h_read (Some pa)) rd value)
    (bv_add_Z pc 4)) [] in
  let sys' := scalar_source_board_tick (scalar_source_board next sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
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
  ram_word32 ram pc = scalar_lr_d_x10_x12 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  is_aligned pa W8 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccLoad = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) next ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    R_scalar_board_boundary sys' next final /\
    R_sail_reservation (hart_reservation next) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv eff pc hi rs1 rd pa
    value ic fetch_bus txns h_read next sys' Hsize Hboundary HS Hwait Hnone Hprofile
    Hsatp Hstatus Hpmm Hlegal Hbare_fetch Hbare_load Halign_pc Hraw Hrange_pc Hpmp_pc
    Halign Hrange Hpmp Hcy Hir.
  eapply (scalar_sail_board_lr_w8_macro_from_fetch ram_size sys h s step_no
    (ram_word32 ram pc) false false rd rs1 (hart_tlb h) ic fetch_bus
    ltac:(lia) Hboundary HS Hwait Hnone Hbare_load Halign Hrange Hpmp);
    [exact (scalar_sail_board_bare_lr_fixed_fetch ram_size h s rom ram Hsize
      Hprofile Hsatp Hbare_fetch Halign_pc Hraw Hrange_pc Hpmp_pc Hlegal) | | |exact Hcy|exact Hir].
  - intros body Hrelated Hcontrols.
    assert (Hpaging_body : scalar_paging_registers cs eff body).
    { exact (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp). }
    assert (HSbody : @eq_vec 1
        (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
    { assert (Hsame : ST.register_lookup sail_r_misa body =
          ST.register_lookup sail_r_misa s).
      { transitivity (csr_misa (hart_csr h)).
        - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrelated)).
        - symmetry. exact (R_mc_misa _ _ (R_hart_machine_csrs _ _
            (scalar_boundary_hart_related _ _ _ Hboundary))). }
      now rewrite Hsame. }
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    pose proof (scalar_board_sv39_controls_frame s body Hcontrols
      (scalar_boundary_controls _ _ _ Hboundary)) as Hbody_controls.
    destruct (sail_board_lr_checked_read_w8_from_profile ram_size cs body rom ram pa eff false false
      ltac:(lia) Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp
      (scalar_board_sv39_pma _ Hbody_controls) (scalar_board_sv39_htif _ Hbody_controls))
      as [tread Hchecked].
    assert (Hvalid : paddr_valid pa = true).
    { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
      unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936).
      change (bv_unsigned pa + 8 <= 0x80000000 + ram_size) in Hhi. lia. }
    destruct (sail_aligned_atomic_virtual_geometry pa AW8 Halign) as [Halign_virt Hsplit].
    assert (Hoffset : bv_add (read_xreg h_read rs1) (sext64 (Z_to_bv 12 0)) = pa).
    { change (@add_vec_int 64 pa 0 = pa). apply ScalarAccessVirtualRead.add_addr_zero. }
    destruct (scalar_sail_board_bare_lr_execute_loadres_w8_prepared board h_read body mem
      pa false false rs1 rd tread Hrelated Hpaging_body Hstatus HSbody Hpmm_body Hbare_load
      eq_refl Hoffset Hvalid Halign ltac:(intros T e [regs memory]; reflexivity) Hchecked
      Halign_virt Hsplit) as (trace & Hexecute & _).
    now exists trace.
  - unfold fetch_bus. apply Forall_cons.
    + split; [exact I | eexists; reflexivity].
    + apply Forall_cons.
      * split; [exact I | eexists; reflexivity].
      * constructor.
Qed.
