(** * Encoded AMO.W and AMO.D access faults after successful instruction fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement FenceEquiv BareFetch RamChunks MemComposition
  ScalarAccessAmoEncoding ScalarAccessAmoSailDecode AmoEquivRam
  ScalarAccessBoardAmoMisaligned ScalarAccessBoardPagedFetchFromSource
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_amo_misaligned_macro_from_encoded_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) txns tlb' ic aw op aq rl rd rs1 rs2 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let fva := read_xreg h rs1 in
  let code := exception_code ExcStoreAccessFault in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  raw = scalar_amo_word aw op aq rl rs1 rs2 rd ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched t_fetch,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  is_aligned fva (atomic_width_to_access aw) = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv eff fva code outcome delegated vec
    target_priv h_read htrap sys_final Hboundary HS Hwait Hnone Hraw Hfetch Htrace
    Halign Hpaging Hsatp Hstatus Hpmm Hepc Hsd Hmachine Hvec Hclock.
  refine (scalar_sail_board_amo_misaligned_macro_from_fetch ram_size sys h s step_no
    raw txns tlb' ic aw op aq rl rd rs1 rs2 Hboundary HS Hwait Hnone _
    Htrace Halign Hpaging Hsatp Hstatus Hpmm Hepc Hsd Hmachine Hvec Hclock).
  intros sampled Hsample Hsample_cache Hcontrols Hmisa.
  destruct (Hfetch sampled Hsample Hsample_cache Hcontrols Hmisa)
    as (Hsource & Hbus & fetched & tfetch & Hsail & Hcache & Hframe).
  assert (Hsource_decode : decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2)).
  { rewrite Hraw. apply scalar_amo_decode. }
  rewrite Hsource_decode in Hsource.
  split; [exact Hsource |]. split; [exact Hbus |].
  exists fetched, tfetch, [].
  split; [exact Hsail |]. split; [|now split].
  rewrite Hraw, sail_decode_amo_symbolic. destruct aw; constructor.
Qed.

Theorem scalar_sail_board_paged_amo_misaligned_encoded_macro `{FloatOps}
    ram_size sys h s step_no fetch_pa walk tlb' aw op aq rl rd rs1 rs2 :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let raw := ram_word32 ram fetch_pa in
  let hi := bv_add_Z fetch_pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) fetch_pa (ram_half ram fetch_pa))
    hi (ram_half ram hi) in
  let txns := (walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++ [ram_read_txn ram RFetch (hi, W2)] in
  let fva := read_xreg h rs1 in
  let code := exception_code ExcStoreAccessFault in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let h_read := set_icache (set_tlb h tlb') ic in
  let htrap := apply_trap h_read false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  raw = scalar_amo_word aw op aq rl rs1 rs2 rd ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk fetch_pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  is_aligned fva (atomic_width_to_access aw) = false ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv eff raw hi ic txns fva
    code outcome delegated vec target_priv h_read htrap sys_final
    Hsize Hboundary HS Hwait Hnone Hraw Hlegal Hactive Halign_pc Htrans Hwalk Hrange Hpmp
    Halign Hpaging Hsatp Hstatus Hpmm Hepc Hsd Hmachine Hvec Hclock.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw.
    rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
    rewrite scalar_amo_opcode. apply bv_eq. reflexivity. }
  refine (scalar_sail_board_amo_misaligned_macro_from_encoded_fetch ram_size sys h s step_no
    raw txns tlb' ic aw op aq rl rd rs1 rs2 Hboundary HS Hwait Hnone Hraw _ _
    Halign Hpaging Hsatp Hstatus Hpmm Hepc Hsd Hmachine Hvec Hclock).
  - intros sampled Hsample Hcache Hcontrols _.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram fetch_pa tlb' walk
      Hsize Hsample Hcache Hpaging Hsatp Hcontrols Hlegal Hactive Halign_pc Hword Htrans Hwalk Hrange Hpmp)
      as (Hsource & Hbus & fetched & trace & Hsail & _ & Hcache' & Hframe).
    split; [exact Hsource |]. split; [exact Hbus |].
    exists fetched, trace. now split; [|split].
  - unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption.
Qed.
