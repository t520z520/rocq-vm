(** * Generated SC.D success body after a direct source Sv39 walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv LrScEquiv PmpEquiv ScalarAccessPaging ScalarAccessPmaRangeComposition
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessBoardControls ScalarAccessBoardRamPma ScalarAccessBoardScRamPolicy
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardTranslationProfile ScalarAccessBoardSourceWalk
  ScalarAccessSourceWalk ScalarAccessDirectTranslationCache
  ScalarAccessScSetup ScalarAccessAtomicSourceTranslation Sv39EquivAtomicPermission
  Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardScVmemWrite ScalarAccessBoardScVmemExec
  ScalarAccessBoardPagedScAfterTranslation ScalarAccessVirtualRead ScalarAccessPointerMask
  ScalarAccessTranslatedAlignment ScalarAccessBoardScRamSuccess ScalarAccessBoardLrMacro
  ScalarAccessBoardScExecuteAfterTranslation ScalarAccessBoardLrReservationState
  MachineRegisterEquiv FenceEquiv XRegBridge.

Open Scope Z_scope.

Local Lemma scalar_sc_match_R_hart_tlb_irrelevant h tlb s :
  R_hart (set_tlb h tlb) s -> R_hart h s.
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

(** The SC.D reservation-match body after fetch. A direct source Sv39 walk
    yields the real Sail TLB fill, followed by the configured RAM announce and
    write, virtual-write success, and STORECON retirement. *)
Theorem sail_board_paged_sc_match_body_from_source_walk `{FloatOps}
    ram_size h_read body s mem rom ram (va pa : paddr) aq rl rs1 rs2 rd tlb_data data_walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h_read in
  let priv := hart_priv h_read in
  let eff := effective_priv cs priv AccStore in
  let handle := sail_scalar_physical_effects board in
  let payload := read_xreg h_read rs2 in
  let mem_final := mkSailPhysicalMemory rom (mem_write_bytes ram pa (word_to_le_bytes W8 payload)) in
  0 < ram_size <= 0x80000000 ->
  mem = mkSailPhysicalMemory rom ram ->
  R_hart h_read body ->
  scalar_board_controls_preserved s body ->
  R_scalar_direct_translation_cache (hart_tlb h_read) body ->
  ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
  R_sail_reservation (hart_reservation h_read) s ->
  scalar_board_sv39_controls s ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  is_aligned va W8 = true ->
  is_aligned pa W8 = true ->
  read_xreg h_read rs1 = va ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  reservation_matches cfg (hart_reservation h_read) pa = true ->
  translate_addr_direct cfg cs (hart_tlb h_read) priv AccStore va data_walk
    (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_walk ram ram ->
  scalar_ram_pte_reads_paired cfg cs (vb_ram_base board) (vb_ram_size board) va body ram ->
  exists translated ttranslation tannounce twrite tvmem texecute,
    R_scalar_direct_translation_cache tlb_data translated /\
    R_hart h_read translated /\
    R_sail_reservation (hart_reservation h_read) translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va)
        (ST.StoreConditional (aq, rl, ST.Data)) (pmp_sail_priv eff))
      (body, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
      (translated, mem) ttranslation /\
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff)
      (ST.StoreConditional (aq, rl, ST.Data)) ST.PBMT_PMA (aq && rl) rl true)
      (translated, mem) (Values.Ok tt) (translated, mem) tannounce /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 payload (pmp_sail_priv eff)
      (ST.StoreConditional (aq, rl, ST.Data)) ST.PBMT_PMA (aq && rl) rl true)
      (translated, mem) (Values.Ok true) (translated, mem_final) twrite /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 payload
        (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
      (body, mem) (Values.Ok true) (translated, mem_final) tvmem /\
    sail_run handle (Sail.execute
      (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, 8, ST.Regidx rd)))
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation translated None) rd
        (sail_sc_result_value true), mem_final) texecute.
Proof.
  intros board cfg cs priv eff handle payload mem_final Hsize Hmem Hrelated Hcontrols Hcache Hres_reg
    Hreservation Hboard_controls Hprofile Hsatp Hstatus Hlegal Hpmm Hactive Hcanonical
    Halign_va Halign_pa Hva Hrange Hpmp Hmatch Hsource Hbus Hreads.
  subst mem.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  assert (Hnonmachine : eff <> PrivM).
  { intro Heff. unfold translation_active in Hactive. now rewrite Heff in Hactive. }
  pose proof (scalar_paging_registers_from_hart h_read body eff Hrelated Hprofile Hsatp)
    as Hpaging_body.
  pose proof (scalar_board_sv39_controls_frame s body Hcontrols Hboard_controls)
    as Hboard_controls_body.
  pose proof Hboard_controls_body as Hboard_controls_fields.
  destruct Hboard_controls_fields as [Hpma_table Hhtif Hukte Hsse Hpbmte].
  pose proof (Hpaging_body Hnonmachine) as Hpaging_body_fields.
  destruct Hpaging_body_fields as (_ & Hmisa_body & Hsxl_body & _).
  assert (Hpmm_body : scalar_pmm_disabled body eff).
  { eapply scalar_board_controls_frame_pmm; eassumption. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff)).
  { destruct eff; constructor || contradiction. }
  destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_read body
    rom ram AccStore (ST.StoreConditional (aq, rl, ST.Data)) va data_walk pa tlb_data
    Hrelated Hcache Hpaging_body (Sv39AtomicPermSC aq rl) (fun _ => Hukte) Hsse Hpbmte
    Hreads Hsource Hbus)
    as (translated & ttranslation & Htranslation & _ & Hnew_hart & Hnew_cache & Hframe).
  pose proof (scalar_sc_match_R_hart_tlb_irrelevant h_read tlb_data translated Hnew_hart)
    as Hrelated_translated.
  assert (Hcontrol_frame : scalar_board_controls_preserved body translated).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hframe by discriminate; reflexivity. }
  pose proof (scalar_board_sv39_controls_frame body translated Hcontrol_frame
    Hboard_controls_body) as Hboard_controls_translated.
  destruct Hboard_controls_translated as [Hpma_table_trans Hhtif_trans Hukte_trans
    Hsse_trans Hpbmte_trans].
  destruct (sail_board_sc_ram_w8_commit_from_profile ram_size cs translated
    rom ram pa eff aq rl payload Hsize Hrange Halign_pa
    (R_hart_pmp _ _ Hrelated_translated) Hlegal Hpmp Hpma_table_trans Hhtif_trans)
    as (tannounce & twrite & Hannounce & Hcommit).
  destruct (sail_aligned_atomic_virtual_geometry va AW8 Halign_va)
    as [Halign_virt Hsplit].
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h_read body Hrelated)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = pmp_sail_priv priv).
  { pose proof (R_hart_privilege h_read body Hrelated) as Hpriv_body.
    change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = sail_privilege_of priv)
      in Hpriv_body. destruct priv; exact Hpriv_body. }
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board body mem eff aq rl
    Hmisa_body Hpmm_body) as [tpmlen Hpmlen].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff body Hpaging_body)
    as [tmode Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_sc_setup board h_read body mem cs priv aq rl rs1
    (Z_to_bv 12 0) W8 0 tpmlen _ tmode (R_hart_xregs _ _ Hrelated) Hstatus_reg Hcur
    Hmpv Hmpp Hpmlen eq_refl Hmode_physical) as (tinfo & taddr & Hinfo & Haddr).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  rewrite Hva in Haddr.
  try replace (Sail.sign_extend' 64 (Z_to_bv 12 0)) with (Sail.zeros' 64) in Haddr
    by reflexivity.
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1)
      (Sail.sign_extend' 64 (Sail.zeros' 12))
      (ST.StoreConditional (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 8)
    (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr
      (bv_add va (sext64 (Z_to_bv 12 0))))) (body, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  assert (Hreservation_body : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *. cbn [set_icache set_tlb] in *.
    rewrite Hres_reg. exact Hreservation. }
  assert (Hreservation_translated : R_sail_reservation (hart_reservation h_read) translated).
  { unfold R_sail_reservation in *. rewrite Hframe by discriminate.
    exact Hreservation_body. }
  destruct (sail_board_paged_sc_vmem_match_w8_after_translation board h_read body translated
    mem mem_final va pa aq rl rs1 payload tinfo taddr ttranslation tannounce twrite
    ltac:(intros T e0 [regs memory]; reflexivity) Hpaging_body Hactive eq_refl
    Hreservation_translated Hmatch Halign_virt Hsplit Htranslation Hinfo Haddr Hannounce Hcommit)
    as [tvmem Hvmem].
  destruct (sail_board_sc_exec_w8_after_translation board h_read body translated mem mem_final
    aq rl rs1 rs2 rd true tvmem Hrelated Hrelated_translated Hvmem)
    as (texecute & Hexecute & _).
  exists translated, ttranslation, tannounce, twrite, tvmem, texecute.
  split; [exact Hnew_cache|].
  split; [exact Hrelated_translated|].
  split; [exact Hreservation_translated|].
  split; [exact Hframe|].
  split; [exact Htranslation|].
  split; [exact Hannounce|].
  split; [exact Hcommit|].
  split; [exact Hvmem|].
  exact Hexecute.
Qed.
