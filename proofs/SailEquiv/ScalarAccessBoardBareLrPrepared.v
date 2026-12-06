(** * Prepared Bare LR.D body from generated setup and checked-read runs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  XRegBridge SailScalarPhysicalBus ScalarAccessAddressing ScalarAccessPaging
  ScalarAccessBareTranslation ScalarAccessPointerMask ScalarAccessLrPmlen
  ScalarAccessLrSetup SailPhysicalBus ScalarAccessBoardLrCheckedRead ScalarAccessBoardBareLrVmemRead
  ScalarAccessBoardLrReservationState ScalarMstatusModePreservation IrqEquivTimerProfile
  MachineRegisterEquiv ScalarAccessPmaRangeComposition.

Open Scope Z_scope.

(** Prepare one actual generated Bare LR.D body. PMA/PMP/aperture checks are
    represented by the supplied successful [checked_mem_read] run; all other
    setup around it is derived from the source related state. *)
Theorem scalar_sail_board_bare_lr_execute_loadres_w8_prepared `{FloatOps}
    bcfg h s mem pa aq rl rs1 rd tread :
  R_hart h s ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) s ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false ->
  pa = read_xreg h rs1 ->
  bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0)) = pa ->
  paddr_valid pa = true ->
  is_aligned pa W8 = true ->
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad))
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) tread ->
  Sail.is_aligned_vaddr (ST.Virtaddr pa) 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr pa)) 8 =
    ST.returnM (8, 0) ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) 8 (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_sail_set_reservation s (Some pa)) rd
      (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa), mem) trace /\
  R_hart (write_xreg (set_reservation h (Some pa)) rd
      (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa))
    (sail_xwrite (scalar_sail_set_reservation s (Some pa)) rd
      (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa)).
Proof.
  intros Hrelated Hpaging Hstatus Hmisa Hpmm Hbare Hpa Hoffset Hvalid Haligned
    Hnoextra Hchecked Haligned_v Hsplit.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (value := scalar_sail_lr_ram_read_value (sail_main_ram mem) pa).
  fold cs eff in Hbare.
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
  try rewrite <- Hpa in Haddr.
  try replace (Sail.sign_extend' 64 (Z_to_bv 12 0)) with (Sail.zeros' 64) in Haddr
    by reflexivity.
  assert (Hzero : bv_add pa (sext64 (Z_to_bv 12 0)) = pa).
  { rewrite Hpa. rewrite Hpa in Hoffset. exact Hoffset. }
  change (sail_run (sail_scalar_physical_effects bcfg)
    (Sail.get_transformed_data_addr (ST.Regidx rs1)
      (Sail.sign_extend' 64 (Sail.zeros' 12)) (ST.LoadReserved (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (width_bytes_Z W8))
    (s, mem)
    (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add pa (sext64 (Z_to_bv 12 0)))))
    (s, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hpaging)
    as [tpaging Hpaging_run].
  rewrite Hbare in Hpaging_run.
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
  set (post_priv := ST.register_lookup priv_reg (scalar_sail_set_reservation s (Some pa))).
  assert (Hpost_exists : exists tpost, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg)
      (scalar_sail_set_reservation s (Some pa), mem)
      post_priv
      (scalar_sail_set_reservation s (Some pa), mem) tpost).
  { unfold post_priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpost_exists as [tpost Hpost].
  pose proof (sail_lr_memory_trigger_before_disabled
    priv (ST.Virtaddr pa) 8 ai) as Hbefore.
  pose proof (sail_lr_memory_trigger_after_disabled
    post_priv (ST.Virtaddr pa) value ai) as Hafter.
  destruct (scalar_sail_board_bare_lr_vmem_read_w8
    bcfg h cs eff s mem pa aq rl ai rs1 priv post_priv
    tread tinfo taddr tpriv tpaging tpost
    Hrelated Hpaging Hbare eq_refl Hvalid Haligned Hnoextra Hchecked
    Hinfo_ai Haddr Hpriv Hbefore Haligned_v Hsplit Hpaging_run Hpost Hafter)
    (* Exact generated access setup, trigger checks, and translation/read runs. *)
    as [tvmem [Hvmem [Hrelated_res Hsail_res]]].
  destruct (@scalar_sail_board_lr_execute_loadres_w8_from_vmem H
    bcfg h s mem pa aq rl rs1 rd value tvmem Hrelated_res Hvmem)
    as [texecute [Hexecute Hrelated_write]].
  exists texecute. split; [exact Hexecute | exact Hrelated_write].
Qed.
