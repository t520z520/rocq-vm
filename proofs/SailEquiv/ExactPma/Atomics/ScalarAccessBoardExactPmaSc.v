(** * Store-conditional through the exact board PMA and RAM *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAtomicRamPolicy ScalarAccessScPma ScalarAccessBootPma
  ScalarAccessPmaRangeComposition ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardScWrite ScalarAccessBoardScWriteEa ScalarAccessBoardScCheckedWrite
  ScalarAccessBoardScWriteW4 ScalarAccessBoardScRamEffects ScalarAccessBoardLrPma
  ScalarAccessBoardScWordExec ScalarAccessBoardScVmemWrite ScalarAccessBoardScVmemExec
  ScalarAccessBoardScExecuteAfterTranslation ScalarAccessBoardLrReservationState
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPmaTranslation
  MemComposition RamWriteAdapter LrScEquiv XRegBridge SailPostlude ScalarAccessPaging
  SailMacro SeqMacroOutcome ClockBridge MacroSchedule ICacheBoundary IrqEquivUpdateFull IrqEquivTimerProfile RamChunks
  BoundaryOutcomeAgreement ScalarAccessBoardMisaProfile ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaScPhysical
  ScalarAccessScSetup ScalarAccessSourceWalk ScalarAccessAtomicSourceTranslation
  Sv39EquivAtomicPermission Sv39EquivWalkBody ScalarAccessVirtualRead MachineRegisterEquiv FenceEquiv
  ScalarAccessDirectTranslationCache ScalarAccessTranslatedAlignment ScalarAccessBoardRamPma
  ScalarAccessBoardExactPmaTranslationReflect ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation WfiBoundary
  ScalarAccessBareTranslation ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessLrScRawDecode ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaAtomicRound.
Import ListNotations.

Open Scope Z_scope.

Definition scalar_exact_sc_payload aw (data : word64) :
    mword (8 * width_bytes_Z (atomic_width_to_access aw)) :=
  match aw as a return mword (8 * width_bytes_Z (atomic_width_to_access a)) with
  | AW4 => bv_extract 0 32 data
  | AW8 => data
  end.

Local Lemma scalar_exact_sc_word_source_bytes (data : word64) :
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

Definition scalar_exact_sc_ram_after aw (matched : bool) ram pa (data : word64) :=
  if matched then mem_write_bytes ram pa (word_to_le_bytes (atomic_width_to_access aw) data)
  else ram.

(** Both generated reservation outcomes inspect the translated RAM address.
    A miss performs the permission check without an announcement or write. *)
Theorem sail_exact_board_sc_translate_and_write ram_size cs s translated rom ram
    va pa aw priv aq rl ai rsrv ttranslation (data : word64) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let matched := reservation_matches cfg rsrv pa in
  let ram_after := scalar_exact_sc_ram_after aw matched ram pa data in
  0 < ram_size <= 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv priv ->
  R_sail_reservation rsrv translated ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  exists trace, sail_run handle
    (Sail.translate_and_write_value va width (scalar_exact_sc_payload aw data) kind ai
      (aq && rl) rl true)
    (s, mem) (Values.Ok matched) (translated, mkSailPhysicalMemory rom ram_after) trace.
Proof.
  intros board cfg w width mem handle kind matched ram_after Hsize Hai Hres Hrange Halign
    Hpmp Hlegal Hallow Htable Hhtif Htranslate.
  destruct (scalar_sail_board_sc_match_reservation board translated mem rsrv pa eq_refl Hres)
    as [tmatch Hmatch].
  change (sail_run handle (Sail.match_reservation (Sail.bits_of_physaddr (ST.Physaddr pa)))
    (translated, mem) matched (translated, mem) tmatch) in Hmatch.
  unfold ram_after, scalar_exact_sc_ram_after.
  destruct matched.
  - destruct aw.
    + destruct (sail_exact_board_sc_ram_w4_commit ram_size cs translated rom ram pa priv aq rl
        (bv_extract 0 32 data) Hsize Hrange Halign Hpmp Hlegal Hallow Htable Hhtif)
        as (tea & tw & Hannounce & Hcommit).
      change (sail_run handle
        (Sail.mem_write_value (ST.Physaddr pa) 4 (bv_extract 0 32 data) (pmp_sail_priv priv)
          kind ST.PBMT_PMA (aq && rl) rl true)
        (translated, mem) (Values.Ok true)
        (translated, mkSailPhysicalMemory rom
          (mem_write_bytes ram pa (word_to_le_bytes W4
            (Z_to_bv 64 (bv_unsigned (bv_extract 0 32 data)))))) tw) in Hcommit.
      rewrite scalar_exact_sc_word_source_bytes in Hcommit.
      exists (ttranslation ++ tmatch ++ tea ++ tw)%list.
      apply (sail_sc_translate_and_write_match handle va (ST.Physaddr pa)
        ST.PBMT_PMA W4 aq rl ai (bv_extract 0 32 data) (s, mem) (translated, mem)
        (translated, mem) _ true ttranslation tmatch tea tw);
        [exact Htranslate|exact Hmatch|rewrite Hai; exact Hannounce|rewrite Hai; exact Hcommit].
    + destruct (sail_exact_board_sc_ram_w8_commit ram_size cs translated rom ram pa priv aq rl
        data Hsize Hrange Halign Hpmp Hlegal Hallow Htable Hhtif)
        as (tea & tw & Hannounce & Hcommit).
      exists (ttranslation ++ tmatch ++ tea ++ tw)%list.
      apply (sail_sc_translate_and_write_match handle va (ST.Physaddr pa)
        ST.PBMT_PMA W8 aq rl ai data (s, mem) (translated, mem)
        (translated, mem) _ true ttranslation tmatch tea tw);
        [exact Htranslate|exact Hmatch|rewrite Hai; exact Hannounce|rewrite Hai; exact Hcommit].
  - destruct (sail_exact_board_sc_ram_phys_check ram_size cs translated rom ram pa aw priv aq rl
      Hsize Hrange Halign Hpmp Hlegal Hallow Htable) as [tpolicy Hpolicy].
    exists (ttranslation ++ tmatch ++ tpolicy)%list.
    eapply (sail_sc_translate_and_write_miss handle va (ST.Physaddr pa)
      ST.PBMT_PMA w aq rl ai (scalar_exact_sc_payload aw data) (s, mem) (translated, mem)
      _ ttranslation tmatch tpolicy);
      [exact Htranslate|exact Hmatch|rewrite Hai; exact Hpolicy].
Qed.

(** The same one-fragment virtual path is used in Bare and Sv39. The
    translation's output state is retained even on a failed reservation. *)
Theorem sail_exact_board_sc_vmem_from_translation ram_size cs s translated rom ram
    va pa aw priv aq rl rs1 rsrv paged tinfo taddr tpaging ttranslation (data : word64) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let payload := scalar_exact_sc_payload aw data in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va_reg := ST.Virtaddr va in
  let matched := reservation_matches cfg rsrv pa in
  let ram_after := scalar_exact_sc_ram_after aw matched ram pa data in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = true ->
  R_sail_reservation rsrv translated ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  sail_run handle (Sail.default_access_info kind) (s, mem) ai (s, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai width)
    (s, mem) (ST.Ext_DataAddr_OK va_reg) (s, mem) taddr ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr va_reg kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  exists trace, sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) width payload kind (aq && rl) rl true)
    (s, mem) (Values.Ok matched) (translated, mkSailPhysicalMemory rom ram_after) trace.
Proof.
  intros board cfg w width payload mem handle kind ai va_reg matched ram_after
    Hsize Halign Hres Hrange Hphysical Hpmp Hlegal Hallow Htable Hhtif Hinfo Haddr Hpage Htranslate.
  destruct (sail_exact_board_sc_translate_and_write ram_size cs s translated rom ram
    va_reg pa aw priv aq rl ai rsrv ttranslation data
    Hsize eq_refl Hres Hrange Hphysical Hpmp Hlegal Hallow Htable Hhtif Htranslate)
    as [twrite Hwrite].
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Halign_virt Hsplit].
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup priv_reg s).
  assert (Hbefore : exists tpriv, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) current (s, mem) tpriv).
  { unfold current, handle. eexists. eapply SailRunNext; [reflexivity|constructor]. }
  destruct Hbefore as [tpriv Hread].
  destruct (sail_vmem_write_addr_aligned_sc handle Hnoextra va_reg w ai aq rl payload
    (s, mem) (translated, mkSailPhysicalMemory rom ram_after) current paged width 0
    tpriv tpaging twrite Hread
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign_virt Hsplit Hpage Hwrite) as (twrite_addr & Hwrite_addr & _).
  exists (tinfo ++ taddr ++ twrite_addr)%list.
  exact (sail_vmem_write_sc_success handle Hnoextra (ST.Regidx rs1) (Sail.zeros' 64)
    w aq rl va_reg ai payload (s, mem) (s, mem)
    (translated, mkSailPhysicalMemory rom ram_after) matched
    tinfo taddr twrite_addr Hinfo Haddr Hwrite_addr).
Qed.

Local Lemma sail_exact_board_sc_execute_after_vmem board h s translated mem mem_final aw
    aq rl rs1 rs2 rd success tvmem :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z (atomic_width_to_access aw) in
  let result := sail_sc_result_value success in
  R_xregs h s ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) width
      (scalar_exact_sc_payload aw (read_xreg h rs2))
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    (s, mem) (Values.Ok success) (translated, mem_final) tvmem ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd))
      (s, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation translated None) rd result, mem_final) trace.
Proof.
  intros handle width result Hxregs Hvmem.
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tread Hread].
  pose proof (Hxregs rs2) as Hsrc. rewrite <- Hsrc in Hread.
  destruct (sail_wX_bits_runs reject_effects translated rd result) as [twrite Hwrite].
  set (written := sail_xwrite translated rd result).
  assert (Hclear : exists tr, sail_run (with_registers reject_effects)
    (Sail.cancel_reservation tt) written tt (scalar_sail_set_reservation written None) tr).
  { unfold Sail.cancel_reservation, scalar_sail_set_reservation.
    eexists. econstructor; [reflexivity|constructor]. }
  destruct Hclear as [tclear Hclear].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hread'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hwrite) as Hwrite'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hclear) as Hclear'.
  assert (Hcommute : scalar_sail_set_reservation written None =
      sail_xwrite (scalar_sail_set_reservation translated None) rd result).
  { unfold written, scalar_sail_set_reservation, sail_reservation_addr_reg, sail_xwrite.
    destruct (sail_xreg rd); [destruct translated |]; reflexivity. }
  rewrite <- Hcommute.
  destruct aw.
  - exact (sail_execute_storecon_w4_from_vmem handle aq rl rs1 rs2 rd (read_xreg h rs2)
      (s, mem) (translated, mem_final) (written, mem_final)
      (scalar_sail_set_reservation written None, mem_final) success
      tread tvmem twrite tclear Hread' Hvmem Hwrite' Hclear').
  - exact (sail_execute_storecon_w8_from_vmem handle aq rl rs1 rs2 rd (read_xreg h rs2)
      (s, mem) (translated, mem_final) (written, mem_final)
      (scalar_sail_set_reservation written None, mem_final) success
      tread tvmem twrite tclear Hread' Hvmem Hwrite' Hclear').
Qed.

(** Realize SC after a successful direct source translation. The Sail run
    retains a TLB fill and clears the reservation on either outcome. *)
Theorem sail_exact_board_sc_execute_from_source_translation
    ram_size h body rom ram aw aq rl rs1 rs2 rd pa tlb_data data_walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let va := read_xreg h rs1 in
  let data := read_xreg h rs2 in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let matched := reservation_matches cfg (hart_reservation h) pa in
  let ram_after := scalar_exact_sc_ram_after aw matched ram pa data in
  0 < ram_size <= 0x80000000 ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  R_sail_reservation (hart_reservation h) body ->
  scalar_exact_board_sv39_controls ram_size body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) (MachineWord.N_to_word 1 1) = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled body eff ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va data_walk (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_walk ram ram ->
  exists translated trace,
    R_scalar_direct_translation_cache tlb_data translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) /\
    sail_run handle (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width, ST.Regidx rd)))
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation translated None) rd (sail_sc_result_value matched),
        mkSailPhysicalMemory rom ram_after) trace.
Proof.
  intros board cfg cs priv eff w width va data kind mem handle matched ram_after
    Hsize Hrel Hcache Hres Hctrl HS Hprofile Hsatp Hstatus Hlegal Hmask
    Halign Hrange Hallow Hsource Hbus.
  pose proof (scalar_paging_registers_from_hart h body eff Hrel Hprofile Hsatp) as Hpaging.
  pose proof Hctrl as [Htable Hhtif Hukte Hsse Hpbmt].
  assert (Hreads : scalar_ram_pte_reads_paired cfg cs (vb_ram_base board) (vb_ram_size board) va body ram).
  { exact (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va body ram
      (scalar_exact_board_pte_pma_regions ram_size 0 body Hsize Htable)
      (R_hart_pmp _ _ Hrel) Hlegal Hhtif). }
  destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h body rom ram
    AccStore kind va data_walk pa tlb_data Hrel Hcache Hpaging (Sv39AtomicPermSC aq rl)
    (fun _ => Hukte) Hsse Hpbmt Hreads Hsource Hbus)
    as (translated & ttranslation & Htranslated & _ & Hnew_hart & Hnew_cache & Hframe).
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs (hart_tlb h) priv AccStore
    va data_walk pa tlb_data w Hsource Halign) as Halign_pa.
  assert (Hres_trans : R_sail_reservation (hart_reservation h) translated).
  { unfold R_sail_reservation in *. rewrite Hframe by discriminate. exact Hres. }
  destruct (scalar_exact_board_sv39_controls_after_translation ram_size body translated Hframe Hctrl)
    as [Htable_trans Hhtif_trans _ _ _].
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h body Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = pmp_sail_priv priv).
  { exact (R_hart_privilege _ _ Hrel). }
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board body mem eff aq rl HS Hmask)
    as [tpmlen Hpmlen].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff body Hpaging)
    as [tmode Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hphysical_mode.
  destruct (sail_scalar_sc_setup board h body mem cs priv aq rl rs1 (Z_to_bv 12 0) w
     0 tpmlen _ tmode (R_hart_xregs _ _ Hrel) Hstatus_reg Hcur Hmpv Hmpp
     Hpmlen eq_refl Hphysical_mode) as (tinfo & taddr & Hinfo & Haddr).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1)
      (Sail.sign_extend' 64 (Sail.zeros' 12)) kind ai width)
    (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0)))))
    (body, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff body Hpaging)
    as [tpage Hpage].
  destruct (sail_exact_board_sc_vmem_from_translation ram_size cs body translated rom ram va pa aw
    eff aq rl rs1 (hart_reservation h) (translation_active cs eff) tinfo taddr tpage ttranslation data
    Hsize Halign Hres_trans Hrange Halign_pa (R_hart_pmp _ _ Hnew_hart) Hlegal
    Hallow Htable_trans Hhtif_trans Hinfo Haddr Hpage Htranslated) as [tvmem Hvmem].
  destruct (sail_exact_board_sc_execute_after_vmem board h body translated mem
    (mkSailPhysicalMemory rom ram_after) aw aq rl rs1 rs2 rd matched tvmem
    (R_hart_xregs _ _ Hrel) Hvmem) as [trace Hrun].
  exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hframe|].
  exact Hrun.
Qed.

Local Lemma scalar_exact_sc_source_pma ram_size pa aw :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pma_check_access cfg pa w AccStore true false = Some pma_ram_attrs.
Proof.
  intros board cfg w Hsize Hrange.
  unfold range_contains in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (0x80000000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) in Hhi.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct aw; reflexivity).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  unfold pma_check_access, pma_check_range. rewrite Hvalid.
  unfold cfg, board.
  rewrite scalar_sail_board_ram_pma_lookup by assumption. reflexivity.
Qed.

Definition scalar_exact_sc_data_bus aw (matched : bool) pa (data : word64) (walk : list BusTxn) :=
  walk ++ if matched then
    [(BusStore pa (atomic_width_to_access aw) data, BusOk (Z_to_bv 64 0))]
  else [].

(** A naturally aligned SC on translated RAM retires with the selected
    reservation outcome and the corresponding source bus and RAM state. *)
Theorem scalar_exact_board_sc_from_matched_fetch_with_controls `{FloatOps} sys h s step_no
    raw aw aq rl rd rs1 rs2 tlb ic fetch_bus fetched tf pa tlb_data walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let w := atomic_width_to_access aw in
  let va := read_xreg h rs1 in
  let data := read_xreg h rs2 in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let matched := reservation_matches cfg (hart_reservation h) pa in
  let data_bus := scalar_exact_sc_data_bus aw matched pa data walk in
  let ram_after := scalar_exact_sc_ram_after aw matched ram pa data in
  let value := sail_sc_result_value matched in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_write := write_xreg (set_reservation h_read None) rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_after) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  Forall scalar_ram_load_store_success fetch_bus ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram_after /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory (sys_rom sys) ram_after) trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle cs w va data eff ram mem bus irqs mtime matched data_bus ram_after
    value h_read h_write h_final sys_final Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace
    Hprofile Hsatp Hstatus Hlegal Hmask Halign Hrange Hallow Hsource Hbus.
  destruct Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  rewrite Hdecode in Hsource_fetch.
  set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)).
  assert (Hgenerated : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode). constructor. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_sc_source_pma 0x80000000 pa aw Hsize Hrange) as Hpma.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  eapply (scalar_exact_board_atomic_macro_from_fetch_and_data_translation_with_controls
    0x80000000 sys h s step_no raw (I_SC aw aq rl rd rs1 rs2) sail_insn rd value None
    tlb tlb_data ic fetch_bus data_bus ram_after Hsize Hboundary Hwait Hnone).
  - intros sampled _ _ _ _.
    split; [exact Hsource_fetch|]. split; [exact Hfetch_bus|].
    exists fetched, tf, []. exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hgenerated))).
  - intros body Hbody Hcontrols Hcache Hbody_misa Hbody_res.
    assert (Hctrl : scalar_exact_board_sv39_controls 0x80000000 body).
    { eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
      intros r Hr. apply Hcontrols.
      unfold scalar_exact_board_sv39_control_registers in Hr.
      unfold scalar_board_control_registers. cbn [In] in Hr |- *. tauto. }
    assert (Hres : R_sail_reservation (hart_reservation h) body).
    { unfold R_sail_reservation. rewrite Hbody_res.
      exact (scalar_exact_boundary_reservation _ _ _ _ Hboundary). }
    assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
      (MachineWord.N_to_word 1 1) = true).
    { rewrite Hbody_misa, Hmisa. reflexivity. }
    exact (sail_exact_board_sc_execute_from_source_translation 0x80000000
      (set_icache (set_tlb h tlb) ic) body (sys_rom sys) ram aw aq rl rs1 rs2 rd pa tlb_data walk
      Hsize Hbody Hcache Hres Hctrl HS Hprofile Hsatp Hstatus Hlegal
      (scalar_board_controls_frame_pmm s body eff Hcontrols Hmask)
      Halign Hrange Hallow Hsource Hbus).
  - intros Hstep Hbuffer.
    unfold data_bus, scalar_exact_sc_data_bus, value.
    destruct matched eqn:Hmatched.
    + rewrite sail_sc_success_result_value.
      exact (@StepUsing_SC_Success H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus walk 4 raw tlb ic
        aw aq rl rd rs1 rs2 pa tlb_data pma_ram_attrs (Z_to_bv 64 0) Hwait Hnone Hstep Hbuffer
        Halign Hsource Hallow Hpma Hmatched).
    + rewrite sail_sc_fail_result_value, app_nil_r.
      exact (@StepUsing_SC_Fail H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus walk 4 raw tlb ic
        aw aq rl rd rs1 rs2 pa tlb_data pma_ram_attrs Hwait Hnone Hstep Hbuffer
        Halign Hsource Hallow Hpma (or_intror Hmatched)).
  - unfold data_bus, scalar_exact_sc_data_bus, ram_after, scalar_exact_sc_ram_after.
    eapply bus_txns_step_append; [exact Hbus|].
    destruct matched.
    + econstructor; [now apply Ram_Store | constructor].
    + constructor.
  - eapply Forall_impl with (P := scalar_ram_load_store_success).
    { intros t Ht. exact (proj2 Ht). }
    unfold data_bus, scalar_exact_sc_data_bus. repeat rewrite Forall_app. repeat split.
    + exact Htrace.
    + exact (scalar_direct_success_translation_load_store_trace cfg cs tlb (hart_priv h)
        AccStore va walk pa tlb_data Hsource).
    + destruct matched; [constructor; [split; [exact I|eexists; reflexivity]|constructor]|constructor].
Qed.

Theorem scalar_exact_board_sc_from_matched_fetch `{FloatOps} sys h s step_no
    raw aw aq rl rd rs1 rs2 tlb ic fetch_bus fetched tf pa tlb_data walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let w := atomic_width_to_access aw in
  let va := read_xreg h rs1 in
  let data := read_xreg h rs2 in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let matched := reservation_matches cfg (hart_reservation h) pa in
  let data_bus := scalar_exact_sc_data_bus aw matched pa data walk in
  let ram_after := scalar_exact_sc_ram_after aw matched ram pa data in
  let value := sail_sc_result_value matched in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_write := write_xreg (set_reservation h_read None) rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_after) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  Forall scalar_ram_load_store_success fetch_bus ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram_after /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory (sys_rom sys) ram_after) trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace Hpaging Hsatp Hstatus Hlegal
    Hpmm Halign Hrange Hallow Htranslate Hbus.
  destruct (scalar_exact_board_sc_from_matched_fetch_with_controls
    sys h s step_no raw aw aq rl rd rs1 rs2 tlb ic fetch_bus fetched tf pa tlb_data walk
    Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace Hpaging Hsatp Hstatus Hlegal
    Hpmm Halign Hrange Hallow Htranslate Hbus)
    as (final & trace & Hsource_step & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource_step (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_sc_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 rs2 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic, related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv cs (hart_priv h) AccStore in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      exists pa tlb_data walk,
        range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
        pmp_check (csr_pmp cs) eff pa w AccStore = true /\
        translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        (reservation_matches cfg (hart_reservation h) pa = true ->
          forall addr b, ic !! addr = Some b ->
            bv_unsigned addr < bv_unsigned pa \/
            bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr)).

Theorem scalar_exact_board_sc_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & rs2 & fetched & tf &
      Hop & Hdecode & Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch))
    as (Hmask & Halign & pa & tlb_data & walk & Hrange & Hallow & Htranslate & Hbus & Houtside).
  destruct (scalar_exact_board_sc_from_matched_fetch sys h s (input_step_no i)
    raw aw aq rl rd rs1 rs2 tlb ic txns fetched tf pa tlb_data walk
    Hboundary Hwait Hnone Hop Hdecode Hmatch Htrace Hpaging Hsatp Hstatus Hlegal
    (Hpmm _ Hmask) Halign Hrange Hallow Htranslate Hbus)
    as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
  set (matched := reservation_matches cfg (hart_reservation h) pa).
  set (ram_after := scalar_exact_sc_ram_after aw matched (sys_ram sys) pa (read_xreg h rs2)).
  set (h_final := set_sbuf (retire_to (write_xreg
    (set_reservation (set_icache (set_tlb h tlb_data) ic) None) rd (sail_sc_result_value matched))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_after)).
  exists sys_final, h_final, final, trace.
  split; [exact Hschedule|]. split; [exact Hsail|]. split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hfinal].
    change (icache_byte_matches_ram ram_after (hart_icache h_final)).
    assert (Hfinal_icache : hart_icache h_final = ic).
    { unfold h_final, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    rewrite Hfinal_icache.
    unfold ram_after, scalar_exact_sc_ram_after.
    destruct matched eqn:Hmatched; [|exact Hicache].
    eapply (ram_store_outside_cache_preserves_coherence
      (vb_ram_base board) (vb_ram_size board) pa (atomic_width_to_access aw)
      (read_xreg h rs2) (sys_ram sys) (Z_to_bv 64 0)).
    + unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
      change (0x80000000 <= bv_unsigned pa /\
        bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) <= 0x100000000) in Hrange.
      change (bv_unsigned pa + width_bytes_Z (atomic_width_to_access aw) < 18446744073709551616).
      lia.
    + now apply Ram_Store.
    + now apply Houtside.
    + exact Hicache.
Qed.

End Replay.
