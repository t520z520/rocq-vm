(** * Generated symbolic SC.W execution from a related Bare RAM profile *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  MachineRegisterEquiv XRegBridge LrScEquiv SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessPaging ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarAccessScSetup ScalarAccessPmaRangeComposition IrqEquivTimerProfile
  ScalarAccessVirtualRead ScalarAccessBoardAtomicGeometry ScalarAccessBoardScRamPolicy
  ScalarAccessBoardScWriteW4 ScalarAccessBoardScWordMatch ScalarAccessBoardScWordMiss
  RamWriteAdapter
  ScalarAccessBoardLrReservationState ScalarAccessBootPma Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_sc_word_source_bytes (data : word64) :
  word_to_le_bytes W4 (Z_to_bv 64 (bv_unsigned (bv_extract 0 32 data))) =
    word_to_le_bytes W4 data.
Proof.
  unfold word_to_le_bytes.
  rewrite Z_to_bv_small.
  - change (bv_to_little_endian 4 8 (bv_unsigned (bv_extract 0 32 data)) =
      bv_to_little_endian 4 8 (bv_unsigned data)).
    rewrite bv_extract_0_unsigned.
    unfold bv_wrap, bv_modulus.
    pose proof (bv_to_little_endian_to_bv 4 8
      (bv_to_little_endian 4 8 (bv_unsigned data))) as Hbytes.
    rewrite little_endian_to_bv_to_little_endian in Hbytes by lia.
    apply Hbytes. now rewrite length_bv_to_little_endian.
  - pose proof (bv_unsigned_in_range 32 (bv_extract 0 32 data)) as Hbound.
    change (0 <= bv_unsigned (bv_extract 0 32 data) < 4294967296) in Hbound.
    change (0 <= bv_unsigned (bv_extract 0 32 data) < 18446744073709551616). lia.
Qed.

Theorem sail_board_bare_sc_exec_w4_from_profile ram_size h s rom ram aq rl rs1 rs2 rd :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let pa := read_xreg h rs1 in
  let data := read_xreg h rs2 in
  let success := reservation_matches cfg (hart_reservation h) pa in
  let mem_final := mkSailPhysicalMemory rom
    (if success then mem_write_bytes ram pa (word_to_le_bytes W4 data) else ram) in
  let s_final := sail_xwrite (scalar_sail_set_reservation s None) rd (sail_sc_result_value success) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_sail_reservation (hart_reservation h) s ->
  scalar_paging_registers cs eff s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = false ->
  is_aligned pa W4 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run handle
    (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 4 (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS (s_final, mem_final) trace.
Proof.
  intros board cfg mem handle cs priv eff pa data success mem_final s_final Hsize Hrelated Hres
    Hpaging Hstatus HS Hpmm Hbare Halign Hrange Hlegal Hpmp Htable Hhtif.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
    pmp_sail_priv priv).
  { pose proof (R_hart_privilege h s Hrelated) as Hpriv.
    change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
      sail_privilege_of priv) in Hpriv.
    destruct priv; exact Hpriv. }
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board s mem eff aq rl
    HS Hpmm) as [tpmlen Hpmlen].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging)
    as [tmode Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_sc_setup board h s mem cs priv aq rl rs1
    (Z_to_bv 12 0) W4 0 tpmlen _ tmode (R_hart_xregs _ _ Hrelated) Hstatus_reg Hcur
    Hmpv Hmpp Hpmlen eq_refl Hmode_physical) as (tinfo & taddr & Hinfo & Haddr).
  assert (Hzero : bv_add pa (sext64 (Z_to_bv 12 0)) = pa).
  { change (@add_vec_int 64 pa 0 = pa). apply ScalarAccessVirtualRead.add_addr_zero. }
  set (kind := ST.StoreConditional (aq, rl, ST.Data)).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 4)
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add pa (sext64 (Z_to_bv 12 0)))))
    (s, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  destruct (sail_aligned_atomic_virtual_geometry pa AW4 Halign) as [Halign_virt Hsplit].
  unfold success in *. destruct (reservation_matches cfg (hart_reservation h) pa) eqn:Hmatched.
  - destruct (sail_board_sc_ram_w4_commit_from_profile ram_size cs s rom ram pa eff aq rl (bv_extract 0 32 data)
      Hsize Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp Htable Hhtif)
      as (tea & tw & Hannounce & Hcommit).
    unfold apply_ram_write in Hcommit.
    rewrite scalar_sc_word_source_bytes in Hcommit.
    destruct (sail_board_bare_sc_vmem_match_w4 board h s mem mem_final pa aq rl rs1
      (bv_extract 0 32 data) tinfo taddr tea tw ltac:(intros T e [regs memory]; reflexivity) Hpaging Hbare
      eq_refl Hres Hmatched Halign_virt Hsplit Hinfo Haddr Hannounce Hcommit) as [tvmem Hvmem].
    destruct (sail_board_sc_exec_w4 board h s mem mem_final aq rl rs1 rs2 rd true tvmem
      Hrelated Hvmem) as (trace & Hexecute & _). now exists trace.
  - destruct (sail_board_sc_ram_phys_check_from_profile ram_size cs s rom ram pa AW4 eff
      aq rl Hsize Hrange Halign (R_hart_pmp _ _ Hrelated) Hlegal Hpmp Htable) as [tpolicy Hpolicy].
    destruct (sail_board_bare_sc_vmem_miss_w4 board h s mem pa aq rl rs1
      (bv_extract 0 32 data) tinfo taddr tpolicy ltac:(intros T e [regs memory]; reflexivity) Hpaging Hbare
      eq_refl Hres Hmatched Halign_virt Hsplit Hinfo Haddr Hpolicy) as [tvmem Hvmem].
    destruct (sail_board_sc_exec_w4 board h s mem mem aq rl rs1 rs2 rd false tvmem
      Hrelated Hvmem) as (trace & Hexecute & _). now exists trace.
Qed.
