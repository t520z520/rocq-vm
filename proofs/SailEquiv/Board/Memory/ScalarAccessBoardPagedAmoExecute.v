(** * Generated translated AMO.D body and architectural writeback *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart IntArith PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv
  ScalarAccessLoadState XRegBridge IrqEquivTimerProfile ScalarAccessPaging
  ScalarAccessPointerMask ScalarAccessAddressing ScalarAccessPmaRangeComposition ScalarAccessBoardAtomicGeometry
  Sv39EquivPmpScan ScalarAccessBootPma AmoEquivRam ScalarAccessBoardAmoSetup
  ScalarAccessBoardAmoRamPolicy ScalarAccessBoardAmoRamExecute.

Open Scope Z_scope.

(** Prepare the address in the source paging mode. This prefix carries no
    translation effect and also applies to an early misalignment fault. *)
Theorem sail_board_amo_setup_from_profile cfg h s mem sop aq rl rs1 aw :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let w := atomic_width_to_access aw in
  let access := sail_amo_access sop aq rl in
  let addr := read_xreg h rs1 in
  let handle := sail_scalar_physical_effects cfg in
  R_xregs h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  scalar_paging_registers cs eff s ->
  exists ti ta tp,
    sail_run handle (Sail.default_access_info access) (s, mem) ai (s, mem) ti /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr addr)) (s, mem) ta /\
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) (pmp_sail_priv priv) (s, mem) tp.
Proof.
  intros cs priv eff ai w access addr handle Hregs Hstatus Hcurrent Hmpv Hmpp
    HS Hpmm Hprofile.
  destruct (sail_scalar_amo_pmlen_from_disabled_fields cfg s mem eff sop aq rl HS Hpmm)
    as [tmask Hmask].
  destruct (sail_scalar_default_amo_access_info cfg s mem cs priv sop aq rl 0
    tmask Hstatus Hcurrent Hmpv Hmpp Hmask) as [ti Hinfo].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hprofile) as [tmode Hmode].
  pose (mode := if translation_active cs eff then ST.Sv39 else ST.Bare).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_transformed_address cfg h s mem rs1 (Sail.zeros' 12)
    access ai w eff mode tmode Hregs eq_refl eq_refl Hmode_physical) as [ta Haddr].
  assert (Hoffset : @Sail.sign_extend' 12 64 (Sail.zeros' 12) = Sail.zeros' 64)
    by (apply bv_eq; vm_compute; reflexivity).
  rewrite Hoffset in Haddr.
  assert (Hadd : bv_add addr (sext64 (Sail.zeros' 12)) = addr).
  { apply bv_eq. rewrite bv_add_unsigned.
    replace (bv_unsigned (sext64 (Sail.zeros' 12))) with 0 by reflexivity.
    rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add addr (sext64 (Sail.zeros' 12)))))
    (s, mem) ta) in Haddr.
  rewrite Hadd in Haddr.
  assert (Hcur : exists tp, sail_run handle
      (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) (pmp_sail_priv priv) (s, mem) tp).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := (s, mem)).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s, (s, mem)) =
        Some (pmp_sail_priv priv, (s, mem))).
      now rewrite Hcurrent.
    - constructor. }
  destruct Hcur as [tp Hcur].
  exists ti, ta, tp. repeat split; assumption.
Qed.

(** Complete the AMO body after an actual cache hit or page walk. *)
Theorem scalar_sail_execute_board_paged_amo_d
    ram_size h s translated rom ram op aq rl rs1 rs2 rd tlb' pa ttranslate :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let sop := sail_amoop_of_vm op in
  let h_translated := set_tlb h tlb' in
  let mem := mkSailPhysicalMemory rom ram in
  let old := sail_amo_old_word ram pa W8 in
  let body := sail_xwrite translated rd old in
  let new := eval_amo AW8 op old (read_xreg h rs2) in
  let final_ram := mem_write_bytes ram pa (word_to_le_bytes W8 new) in
  R_hart h s ->
  R_hart h_translated translated ->
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  is_aligned va W8 = true ->
  is_aligned pa W8 = true ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  scalar_paging_registers cs eff s ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (sail_amo_access sop aq rl) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) ttranslate ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  exists trace,
    sail_run handle
      (Sail.execute_AMO (sail_amoop_of_vm op) aq rl
        (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      (s, mkSailPhysicalMemory rom ram) Sail.RETIRE_SUCCESS
      (body, mkSailPhysicalMemory rom final_ram) trace /\
    R_hart (write_xreg h_translated rd old) body.
Proof.
  intros board handle cs priv eff va sop h_translated mem old body new final_ram
    Hrel Hrelated_translated Hsize Hrange Hvalign Halign Hmpv Hmpp HS Hpmm Hprofile Htranslate Hlegal Hallow Htable Hhtif.
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose (mem_final := mkSailPhysicalMemory rom final_ram).
  assert (Hx : R_xregs h s) by exact (rh_xregs h s Hrel).
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv)
    by exact (rh_privilege h s Hrel).
  pose proof (R_mc_mstatus cs s (rh_machine_csrs h s Hrel)) as Hstatus.
  destruct (sail_board_amo_setup_from_profile board h s mem sop aq rl rs1 AW8 Hx Hstatus Hcur
    Hmpv Hmpp HS Hpmm Hprofile)
    as (ti & ta & tp & Hinfo & Haddr & Hpriv).
  destruct (sail_board_amo_d_checks_from_profile ram_size cs translated rom ram pa eff sop aq rl
    Hsize Hrange Halign (rh_pmp h_translated translated Hrelated_translated) Hlegal Hallow Htable Hhtif)
    as (tpma & tpmp & twritable & treadable & Haligned & Hsplit & Hpma & Hpmp & Hwrite & Hread).
  destruct (sail_aligned_atomic_virtual_geometry va AW8 Hvalign) as [Hv _].
  destruct (sail_rX_bits_runs reject_effects translated rs2) as [tsrc Hsrc].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsrc) as Hsrc_board.
  rewrite <- ((rh_xregs h_translated translated Hrelated_translated) rs2) in Hsrc_board.
  destruct (sail_wX_bits_runs reject_effects translated rd old) as [trd Hrd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hrd) as Hrd_board.
  assert (Hpriv_translated :
    ST.register_lookup (ST.R_Privilege ST.cur_privilege) translated = pmp_sail_priv priv)
    by exact (rh_privilege h_translated translated Hrelated_translated).
  assert (Hpost : exists trace, sail_run handle
      (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (body, mem_final) (pmp_sail_priv priv) (body, mem_final) trace).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := (body, mem_final)).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body, (body, mem_final)) =
        Some (pmp_sail_priv priv, (body, mem_final))).
      unfold body. rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
      now rewrite Hpriv_translated.
    - constructor. }
  destruct Hpost as [tpost Hpost].
  destruct (scalar_sail_execute_board_amo_d_from_runs board op aq rl rs1 rs2 rd ai
    (ST.Virtaddr va) pa ST.PBMT_PMA (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    (pmp_sail_priv priv) (pmp_sail_priv priv) (read_xreg h rs2)
    s s s translated body mem mem ti ta tp ttranslate tsrc trd tpost tpma tpmp twritable treadable
    Hv Haligned Hrange Hinfo Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwrite Hread
    Hsrc_board Hrd_board Hpost) as (tea & tread & twrite & Hrun).
  eexists. split; [exact Hrun |].
  now apply R_hart_write_xreg.
Qed.
