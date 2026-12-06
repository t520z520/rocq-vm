(** * Sail realization of a paged source fetch and aligned RAM STORE *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessBootPma ScalarAccessAlignedStoreFrameMacro
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull MacroSchedule FenceEquiv
  ScalarAccessTranslatedAlignment ScalarAccessBoardAlignedStore ScalarAccessBoardPagedFetch
  DirectTlbInvariant BareFetch PrivEquiv_MretSretMacro ScalarAccessBoardPostlude TryStepSuccess
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardControls ScalarAccessBoardSoftwareMip
  ScalarAccessBoardTranslationProfile ScalarAccessBoardPagedAlignedStore
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivWalkBody ScalarAccessExecuteStore.

Import ListNotations.
Open Scope Z_scope.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_sail_board_paged_aligned_store_from_source `{FloatOps} ram_size sys h
    s step_no exit_wait w (imm : mword 12) (rs1 rs2 : reg_id)
    (fetch_pa pa : paddr) tlb1 tlb2 fetch_walk walk :
  let bcfg := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg bcfg 0 in
  let translate := translate_addr_direct in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let irqs := input_hart_irqs input in
  let mtime := input_mtime input in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let len := width_bytes w in
  let raw := ram_word32 ram fetch_pa in
  let fetch_hi := bv_add_Z fetch_pa 2 in
  let ic_lo := icache_insert_half (hart_icache h) fetch_pa (ram_half ram fetch_pa) in
  let ic1 := icache_insert_half ic_lo fetch_hi (ram_half ram fetch_hi) in
  let fetch_bus := (fetch_walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (fetch_hi, W2)] in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let value := scalar_store_payload w (read_xreg h rs2) in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1)
    (sbuf_enqueue_bytes_aux pa (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value)) in
  let data_bus := walk ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame cs s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  raw = encode_store w imm rs1 rs2 ->
  tlb_slot_unique (hart_tlb h) ->
  translate cfg cs (hart_tlb h) priv AccFetch (hart_pc h) fetch_walk (TransOk fetch_pa tlb1) ->
  bus_txns_step bus fetch_walk ram ram ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final final_ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final
      (mkSailPhysicalMemory rom final_ram) trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom final_ram
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) final /\
    (exit_wait = false ->
     scalar_source_single_hart sys ->
     sys_harts sys !! 0%nat = Some h ->
     clos_refl_trans SysState (fun before after => sys_step bcfg before EvSilent after)
       sys (scalar_source_board_tick (scalar_source_board h_final sys final_ram))) /\
    R_scalar_direct_translation_cache (hart_tlb h_final) final /\
    scalar_board_controls_preserved s final /\
    scalar_mip_software_frame (hart_csr h_final) final.
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv eff len
    raw fetch_hi ic_lo ic1 fetch_bus va value h_ret h_final final_ram data_bus
    Hsize Hrel Hdev Hsoftware Hcache Hpaging Hsatp Hcontrols HMisa Hwait Hempty Hpending
    Hactive_fetch Hpc Hword Hraw Hunique Hlow Hfetch_walk Hfetch_range Hfetch_pmp Hstatus Hpmm
    Hva Hsource_data Hwalk Hlegal Hallow Hrange Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HMisa Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  set (sample := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_controls_frame.
  destruct (scalar_board_sv39_controls_frame s sample Hsample_controls_frame Hcontrols)
    as [Hsample_pma Hsample_htif Hsample_ukte Hsample_sse Hsample_pbmt].
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sample).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  destruct (scalar_source_direct_translation_runs_sail bcfg cfg h sample rom ram AccFetch
    (hart_pc h) fetch_walk fetch_pa tlb1 Hsample Hsample_cache
    (scalar_paging_registers_from_hart h sample priv Hsample Hpaging Hsatp) Sv39PermFetch
    (fun _ => Hsample_ukte) Hsample_sse Hsample_pbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs (hart_pc h) sample ram Hsize
      (R_hart_pmp _ _ Hsample) Hlegal Hsample_pma Hsample_htif) Hlow Hfetch_walk)
    as (fetched & t_low & Hlow_run & Hfetched & Hfetched_cache & Hfetch_frame).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (h_data := set_tlb h tlb1).
  assert (Hbody : R_hart h_data body) by (unfold body; now apply R_hart_put_sail_nextpc).
  pose proof (scalar_paging_registers_from_hart h_data body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb1 body).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_controls_frame.
  destruct (scalar_board_sv39_controls_frame s body Hbody_controls_frame Hcontrols)
    as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  destruct (scalar_source_direct_translation_runs_sail bcfg cfg h_data body rom ram AccStore
    va walk pa tlb2 Hbody Hbody_cache Hbody_paging Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs va body ram Hsize
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_pma Hbody_htif) Hsource_data Hwalk)
    as (translated & t_data & Hdata_run & Htranslated & Hdata_cache & Htranslate_frame).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid, sail_physical_byte_range in Hrange.
    apply bool_decide_true. change (bv_unsigned pa < 2 ^ 56).
    apply bool_decide_eq_true_1 in Hrange.
    change (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size) in Hrange.
    destruct Hrange as [Hlo Hhi]. change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Htranslated_controls_frame : scalar_board_controls_preserved body translated).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Htranslate_frame by discriminate; reflexivity. }
  assert (Hhtif_translated : ST.register_lookup
      (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { assert (Hbody_controls : scalar_board_sv39_controls body).
    { constructor; assumption. }
    pose proof (scalar_board_sv39_controls_frame body translated
      Htranslated_controls_frame Hbody_controls) as Htranslated_controls.
    exact (scalar_board_sv39_htif _ Htranslated_controls). }
  destruct (scalar_sail_board_paged_aligned_store_macro ram_size sys h s fetched translated
    step_no exit_wait w imm rs1 rs2 fetch_pa pa tlb1 tlb2 fetch_walk walk t_low t_data
    Hsize Hrel Hdev Hsoftware (scalar_board_sv39_pma _ Hcontrols)
    (scalar_board_sv39_htif _ Hcontrols) HMisa Hwait Hempty Hpending
    Hactive_fetch Hpc Hword Hraw Hunique Hlow Hfetch_walk Hlow_run Hfetch_range Hfetch_pmp
    Hfetch_frame Hstatus Hbody_paging
    (scalar_board_controls_frame_pmm s body eff Hbody_controls_frame Hpmm)
    Hva Hsource_data Hwalk Hdata_run Htranslate_frame Hvalid Hlegal Hallow Hrange
    Hhtif_translated Hcycle Hretire)
    as (trace & Hsource & Hsail & Hrelated & Houtcome & Hdevices & Hschedule
      & Hcache_final & Hcontrols_final & Hmip_final).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s Hrel Hwait). }
  exists (tick_clock_state (successful_try_step_state translated)), trace.
  split; [unfold data_bus; rewrite app_assoc; exact Hsource|].
  split; [exact Hsail|]. split; [apply Houtcome; exact Hactive|].
  split; [exact Hrelated|]. split; [exact Hdevices|]. split; [exact Hschedule|].
  split; [exact (Hcache_final Hdata_cache)|]. now split.
Qed.
