(** * Prepared LR.D body from a successful generated cached translation *)
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  XRegBridge SailScalarPhysicalBus ScalarAccessAddressing ScalarAccessPaging
  ScalarAccessBareTranslation ScalarAccessPointerMask ScalarAccessLrPmlen
  ScalarAccessLrSetup SailPhysicalBus ScalarAccessBoardLrCheckedRead
  ScalarAccessBoardLrReservationState ScalarMstatusModePreservation IrqEquivTimerProfile
  MachineRegisterEquiv ScalarAccessPmaRangeComposition
  ScalarAccessBoardLrVirtual ScalarAccessBoardLrVmemRead SailEarlyReturn LrScEquiv
  AmoEquiv_Op ScalarAccessLoadState SailPostlude.

Open Scope Z_scope.

(** Successful translated LR.D.  Address translation may update the
    Sail TLB before the checked physical read and reservation write. *)
Theorem scalar_sail_board_paged_lr_execute_loadres_w8_after_translation `{FloatOps}
    bcfg h s translated mem va pa aq rl rs1 rd ttranslation tread :
  R_hart h s ->
  R_hart h translated ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) s ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true ->
  va = read_xreg h rs1 ->
  bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0)) = va ->
  paddr_valid pa = true ->
  is_aligned pa W8 = true ->
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad))
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (translated, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (translated, mem) tread ->
  Sail.is_aligned_vaddr (ST.Virtaddr va) 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) 8 =
    ST.returnM (8, 0) ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) 8 (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_sail_set_reservation translated (Some pa)) rd
      (Sail.sign_extend' 64 (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa)), mem) trace.
Proof.
  intros Hrelated Htranslated Hpaging Hstatus Hmisa Hpmm Hactive Hva Hoffset Hvalid Haligned
    Hnoextra Htranslation Hchecked Haligned_v Hsplit.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (value := scalar_sail_lr_ram_read_value (sail_main_ram mem) pa).
  fold cs eff in Hactive.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
      pmp_sail_priv (hart_priv h)).
  { pose proof (R_hart_privilege h s Hrelated) as Hpriv.
    unfold R_privilege in Hpriv. destruct (hart_priv h); exact Hpriv. }
  destruct (sail_scalar_lr_pmlen_from_disabled_fields bcfg s mem eff aq rl Hmisa Hpmm)
    as [tpmlen Hpmlen].
  destruct (sail_scalar_default_lr_access_info bcfg s mem cs (hart_priv h) aq rl 0 tpmlen
    Hstatus_reg Hcur Hmpv Hmpp Hpmlen) as [tinfo Hinfo].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging)
    as [tmode Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_transformed_address bcfg h s mem rs1 (Z_to_bv 12 0)
    (ST.LoadReserved (aq, rl, ST.Data))
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    W8 eff (if translation_active cs eff then ST.Sv39 else ST.Bare) tmode
    (R_hart_xregs h s Hrelated) eq_refl eq_refl Hmode_physical) as [taddr Haddr].
  try rewrite Hoffset in Haddr.
  try rewrite <- Hva in Haddr.
  try replace (Sail.sign_extend' 64 (Z_to_bv 12 0)) with (Sail.zeros' 64) in Haddr
    by reflexivity.
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { rewrite Hva. rewrite Hva in Hoffset. exact Hoffset. }
  change (sail_run (sail_scalar_physical_effects bcfg)
    (Sail.get_transformed_data_addr (ST.Regidx rs1)
      (Sail.sign_extend' 64 (Sail.zeros' 12)) (ST.LoadReserved (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (width_bytes_Z W8))
    (s, mem)
    (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0)))))
    (s, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hpaging)
    as [tpaging Hpaging_run].
  rewrite Hactive in Hpaging_run.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hinfo_ai : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
      (s, mem) ai (s, mem) tinfo).
  { exact Hinfo. }
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv_exists : exists tpriv, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg) (s, mem) priv (s, mem) tpriv).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv_exists as [tpriv Hpriv].
  set (post_priv := ST.register_lookup priv_reg (scalar_sail_set_reservation translated (Some pa))).
  assert (Hpost_exists : exists tpost, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg)
      (scalar_sail_set_reservation translated (Some pa), mem)
      post_priv
      (scalar_sail_set_reservation translated (Some pa), mem) tpost).
  { unfold post_priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpost_exists as [tpost Hpost].
  set (handle := sail_scalar_physical_effects bcfg).
  set (kind := ST.LoadReserved (aq, rl, ST.Data)).
  assert (Hread : sail_run handle
    (Sail.mem_read kind ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa) 8 aq (aq && rl) true)
    (translated, mem) (Values.Ok value) (translated, mem) tread).
  { unfold kind. destruct aq, rl; cbn [andb] in *.
    all: replace tread with ((tread ++ []) ++ []) by now rewrite !app_nil_r.
    all: unfold Sail.mem_read, Sail.mem_read_priv_meta.
    all: cbn beta iota zeta.
    all: (eapply sail_run_bind with (tr1 := tread ++ []) (tr2 := []);
      [eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hchecked | constructor]
      | constructor]). }
  assert (Hdata : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) 8 kind ai aq (aq && rl) true)
    (s, mem) (Values.Ok (ST.Physaddr pa, value)) (translated, mem)
    (ttranslation ++ tread ++ [])).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind; [exact Htranslation |].
    eapply sail_run_bind; [exact Hread | constructor]. }
  destruct (sail_aligned_lr_installs_related_reservation h translated pa AW8 Htranslated Hvalid Haligned)
    as (treserve & Hreserve & _ & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hreserve) as Hreserve_board.
  destruct (sail_vmem_read_addr_reserved_single_fragment handle Hnoextra
    (ST.Virtaddr va) W8 ai aq rl (ST.Physaddr pa) value
    (s, mem) (translated, mem) (scalar_sail_set_reservation translated (Some pa), mem)
    priv post_priv true 8 0 tpriv tpaging _ treserve tpost Hpriv
    (sail_lr_memory_trigger_before_disabled priv (ST.Virtaddr va) 8 ai)
    Haligned_v Hsplit Hpaging_run Hdata Hreserve_board Hpost
    ltac:(unfold Sail.match_memory_trigger_after; rewrite sail_sdtrig_disabled; reflexivity))
    as (tread_addr & Haddr_read & _).
  pose proof (sail_vmem_read_lr_success handle Hnoextra
    (ST.Regidx rs1) (Sail.zeros' 64) 8 aq rl (ST.Virtaddr va) value
    (s, mem) ai (s, mem) (scalar_sail_set_reservation translated (Some pa), mem)
    tinfo taddr tread_addr Hinfo_ai Haddr Haddr_read) as Hvmem.
  destruct (sail_wX_bits_runs reject_effects (scalar_sail_set_reservation translated (Some pa)) rd
    (Sail.sign_extend' 64 value)) as [twrite Hwrite].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hwrite) as Hwrite_board.
  exact (sail_execute_LOADRES_from_mem handle (s, mem)
    (scalar_sail_set_reservation translated (Some pa), mem) _ aq rl rs1 8 rd value _ twrite
    eq_refl Hvmem Hwrite_board).
Qed.

Theorem scalar_sail_board_paged_lr_execute_loadres_w8_prepared `{FloatOps}
    bcfg h s mem va pa aq rl rs1 rd ttranslation tread :
  R_hart h s ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) s ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true ->
  va = read_xreg h rs1 ->
  bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0)) = va ->
  paddr_valid pa = true ->
  is_aligned pa W8 = true ->
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) ttranslation ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad))
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) tread ->
  Sail.is_aligned_vaddr (ST.Virtaddr va) 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) 8 =
    ST.returnM (8, 0) ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) 8 (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_sail_set_reservation s (Some pa)) rd
      (Sail.sign_extend' 64 (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa)), mem) trace.
Proof.
  intros.
  eapply scalar_sail_board_paged_lr_execute_loadres_w8_after_translation;
    eassumption.
Qed.
