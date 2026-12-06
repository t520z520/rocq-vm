(** * C.NOP board macro from its concrete RAM halfword *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardCNop ScalarAccessBoardRvcIntWrite
  HartStateEquiv XRegBridge
  ScalarAccessFetchRvc ScalarAccessFetchAlignedRvc
  ScalarAccessSourceRamTrace ScalarAccessBoardBoundary
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessPmaRangeComposition
  ScalarPagingProfilePreservation SatpModePreservation
  IrqEquivTimerProfile
  Sv39EquivPmpScan
  ScalarAccessBoardCachePostlude ScalarAccessUpdateMip SailBoardInputs
  FenceEquiv
  ScalarAccessBoardBoundaryComposition
  ScalarAccessSourceBoardMacro
  SeqMacroOutcome
  BoundaryOutcomeAgreement
  SailIrqUpdate IrqEquivUpdateFull BareFetch RamChunks RvcDecode RvcComposition JumpAlignment ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

(** The low halfword in RAM is the fixed C.NOP encoding. The two physical
    fetch lemmas below cover the two possible four-byte PC alignments; their
    result is normalized to the exact compressed source instruction and the
    exact generated [F_RVC] outcome expected by the macro theorem. *)
Theorem scalar_sail_board_c_nop_macro_from_encoded_halfword `{FloatOps}
    ram_size sys h s step_no pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let lo := ram_half ram pa in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  lo = scalar_board_c_nop_half ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  scalar_rvc_fetch_permitted (vb_ram_base board) (vb_ram_size board) cs priv (hart_pc h) pa ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  let h_read := set_icache (set_tlb h tlb') (icache_insert_half (hart_icache h) pa lo) in
  let h_write := write_xreg h_read rvc_x0 (Z_to_bv 64 0) in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 2) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory rom ram) false final (mkSailPhysicalMemory rom ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s (mkSailPhysicalMemory rom ram) false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq bus cs priv lo txns
    Hsize Hboundary Hpaging Hsatp HS HC Hwait Hnone Hlegal Hencoding
    Htranslate Hwalk Hpermitted Hcy Hir.
  unfold lo in Hencoding.
  assert (Hfetch : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns
      (FetchOk 2 (BitOps.zext32 scalar_board_c_nop_half)
        (Some scalar_board_c_nop_vm_instr) tlb'
        (icache_insert_half (hart_icache h) pa scalar_board_c_nop_half)) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram)
        (ST.F_RVC scalar_board_c_nop_half)
        (fetched, mkSailPhysicalMemory rom ram) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols Hmisa.
    assert (HC_sampled : sail_misa_c_enabled sampled).
    { unfold sail_misa_c_enabled, sail_r_misa, SailPostlude.sail_misa_reg in *.
      now rewrite Hmisa. }
    destruct Hpermitted as [(Halign & Hrange & Hpmp) | (Halign & Hrange & Hpmp)].
    - destruct (scalar_sail_board_aligned_rvc_fetch_from_source
        ram_size 0 h sampled rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp
        Hcontrols Hlegal Halign HC_sampled
        ltac:(change (is_compressed (ram_half ram pa) = true); rewrite Hencoding;
          unfold scalar_board_c_nop_half, c_nop_half; vm_compute; reflexivity)
        Htranslate Hwalk Hrange Hpmp)
        as (Hsource & Hbus & fetched & tf & Hrun & _ & Hcache' & Hframe).
      rewrite Hencoding, scalar_board_c_nop_decodes in Hsource.
      rewrite Hencoding in Hrun.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, tf. split; [exact Hrun|]. split; [exact Hcache'|exact Hframe].
    - destruct (scalar_sail_board_rvc_fetch_from_source
        ram_size 0 h sampled rom ram pa tlb' walk Hsize Hrel Hcache Hpaging Hsatp
        Hcontrols Hlegal Halign HC_sampled
        ltac:(change (is_compressed (ram_half ram pa) = true); rewrite Hencoding;
          unfold scalar_board_c_nop_half, c_nop_half; vm_compute; reflexivity)
        Htranslate Hwalk Hrange Hpmp)
        as (Hsource & Hbus & fetched & tf & Hrun & _ & Hcache' & Hframe).
      rewrite Hencoding, scalar_board_c_nop_decodes in Hsource.
      rewrite Hencoding in Hrun.
      split; [exact Hsource|]. split; [exact Hbus|].
      exists fetched, tf. split; [exact Hrun|]. split; [exact Hcache'|exact Hframe]. }
  assert (Hsource_step : fetch_instr_direct cfg h txns
      (FetchOk 2 (BitOps.zext32 scalar_board_c_nop_half)
        (Some scalar_board_c_nop_vm_instr) tlb'
        (icache_insert_half (hart_icache h) pa scalar_board_c_nop_half)) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome ev => (outcome, ev)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to (write_xreg (set_icache (set_tlb h tlb')
        (icache_insert_half (hart_icache h) pa scalar_board_c_nop_half))
        rvc_x0 (Z_to_bv 64 0)) (bv_add_Z (hart_pc h) 2))).
  { intro Hf.
    eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|].
    left. exists AluADD, rvc_x0, (Z_to_bv 64 0). split; [reflexivity|].
    unfold read_xreg, write_xreg. cbn. reflexivity. }
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. apply Forall_app. split.
    - eapply scalar_direct_success_translation_load_store_trace; exact Htranslate.
    - constructor; [apply scalar_ram_read_txn_success|constructor]. }
  fold lo in Hencoding. rewrite Hencoding.
  assert (Hexec : forall body, R_xregs h body ->
    exists trace, sail_run (with_registers reject_effects)
      (Sail.execute (ST.C_NOP scalar_board_c_nop_imm)) body
      Sail.RETIRE_SUCCESS (sail_xwrite body rvc_x0 (Z_to_bv 64 0)) trace).
  { intros body _. destruct (sail_execute_c_nop_body reject_effects body scalar_board_c_nop_imm)
      as (trace & Hrun). exists trace.
    rewrite scalar_board_c_nop_sail_write_is_identity. exact Hrun. }
  eapply (scalar_sail_board_c_nop_macro_from_fetch ram_size sys h s step_no tlb'
    (icache_insert_half (hart_icache h) pa scalar_board_c_nop_half) txns
    Hboundary HS HC Hwait Hnone Hfetch Hexec Hsource_step Htrace Hcy Hir).
Qed.
