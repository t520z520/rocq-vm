(** * The fixed encoded successful SC.D Bare RAM board round *)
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
  ScalarAccessSourceRamTrace ScalarAccessVirtualRead.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_sc_success_fixed_macro `{FloatOps} ram_size sys h s step_no :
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
  let value := sail_sc_result_value true in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let payload := read_xreg h rs2 in
  let txns := fetch_bus ++ [(BusStore pa W8 payload, BusOk (Z_to_bv 64 0))] in
  let ram_final := mem_write_bytes ram pa (word_to_le_bytes W8 payload) in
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
  reservation_matches cfg (hart_reservation h) pa = true ->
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
    value ic fetch_bus payload txns ram_final mem_final h_read next sys' Hsize Hboundary Hres HS Hwait Hnone Hprofile
    Hsatp Hstatus Hpmm Hlegal Hbare_fetch Hbare_store Halign_pc Hraw Hrange_pc Hpmp_pc
    Halign Hrange Hpmp Hmatched Hcy Hir.
  eapply (scalar_sail_board_bare_sc_success_w8_macro_from_fetch ram_size sys h s step_no
    (ram_word32 ram pc) false false rd rs1 rs2 (hart_tlb h) ic fetch_bus
    ltac:(lia) Hboundary HS Hwait Hnone Hbare_store Halign Hrange Hpmp Hmatched);
    [exact (scalar_sail_board_bare_sc_fixed_fetch ram_size h s rom ram Hsize
      Hprofile Hsatp Hbare_fetch Halign_pc Hraw Hrange_pc Hpmp_pc Hlegal) | | |exact Hcy|exact Hir].
  - intros body Hrelated Hcontrols Hres_reg.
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
    destruct (sail_board_sc_ram_w8_commit_from_profile ram_size cs body rom ram pa eff
      false false payload ltac:(lia) Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp
      (scalar_board_sv39_pma _ Hbody_controls) (scalar_board_sv39_htif _ Hbody_controls))
      as (tea & tw & Hannounce & Hcommit).
    destruct (sail_aligned_atomic_virtual_geometry pa AW8 Halign) as [Halign_virt Hsplit].
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h_read body Hrelated)) as Hstatus_reg.
    assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) body =
      pmp_sail_priv priv).
    { pose proof (R_hart_privilege h_read body Hrelated) as Hpriv.
      change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body =
        sail_privilege_of priv) in Hpriv.
      destruct priv; exact Hpriv. }
    destruct (sail_scalar_sc_pmlen_from_disabled_fields board body mem eff false false
      HSbody Hpmm_body) as [tpmlen Hpmlen].
    destruct (sail_scalar_satp_mode_agrees reject_effects cs eff body Hpaging_body)
      as [tmode Hmode].
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hmode) as Hmode_physical.
    destruct (sail_scalar_sc_setup board h_read body mem cs priv false false rs1
      (Z_to_bv 12 0) W8 0 tpmlen _ tmode (R_hart_xregs _ _ Hrelated) Hstatus_reg Hcur
      Hmpv Hmpp Hpmlen eq_refl Hmode_physical) as (tinfo & taddr & Hinfo & Haddr).
    assert (Hzero : bv_add pa (sext64 (Z_to_bv 12 0)) = pa).
    { change (@add_vec_int 64 pa 0 = pa). apply ScalarAccessVirtualRead.add_addr_zero. }
    set (kind := ST.StoreConditional (false, false, ST.Data)).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    change (sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 8)
      (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add pa (sext64 (Z_to_bv 12 0)))))
      (body, mem) taddr) in Haddr.
    rewrite Hzero in Haddr.
    assert (Hres_body : R_sail_reservation (hart_reservation h_read) body).
    { unfold R_sail_reservation in *. rewrite Hres_reg. exact Hres. }
    destruct (sail_board_bare_sc_vmem_match_w8 board h_read body mem mem_final pa false false rs1
      payload tinfo taddr tea tw ltac:(intros T e [regs memory]; reflexivity) Hpaging_body Hbare_store
      eq_refl Hres_body Hmatched Halign_virt Hsplit Hinfo Haddr Hannounce Hcommit) as [tvmem Hvmem].
    destruct (sail_board_sc_exec_w8 board h_read body mem mem_final false false rs1 rs2 rd true tvmem
      Hrelated Hvmem) as (trace & Hexecute & _).
    now exists trace.
  - unfold fetch_bus. apply Forall_cons.
    + split; [exact I | eexists; reflexivity].
    + apply Forall_cons.
      * split; [exact I | eexists; reflexivity].
      * constructor.
Qed.
