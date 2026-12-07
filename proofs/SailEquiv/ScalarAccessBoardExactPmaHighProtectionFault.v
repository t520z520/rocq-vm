(** * High-half fetch protection fault under the exact runtime PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed PCBridge
  ScalarAccessBoardExactPmaHalfFetch ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardSplitFetch
  ScalarAccessBoardTranslatedFetchProtection ScalarAccessBoardHighFetchProtection
  ScalarAccessDirectTranslationCache ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPma ScalarAccessHalfwordFetch RvcFetchBaseHalfwordPC
  ClockBridge BoundaryOutcomeAgreement BareFetch RamChunks ICacheBoundary FenceEquiv
  JumpAlignment ScalarAccessBoardCoherentAlignedFetch ScalarAccessGeometry
  ScalarAccessFetchProtectionFault Sv39EquivPmpScan.

Open Scope Z_scope.

Theorem scalar_exact_board_high_fetch_protection_fault ram_size h s low_regs fetched rom ram
    pa1 pa2 tlb1 tlb2 low_walk high_walk ttranslate1 ttranslate2 lo_hit :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa1 in
  let txns := scalar_coherent_half_trace ram pa1 low_walk lo_hit ++ high_walk in
  let context := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) hi in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_hart (set_tlb h tlb1) low_regs ->
  R_hart (set_tlb h tlb2) fetched ->
  R_scalar_direct_translation_cache tlb1 low_regs ->
  R_scalar_direct_translation_cache tlb2 fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r low_regs = ST.register_lookup r s) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r low_regs) ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk pa1 tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransOk pa2 tlb2) ->
  bus_txns_step bus low_walk ram ram ->
  bus_txns_step bus high_walk ram ram ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr pc) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa1, ST.PBMT_PMA, tt)) (low_regs, mem) ttranslate1 ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr hi) (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (low_regs, mem) (Values.Ok (ST.Physaddr pa2, ST.PBMT_PMA, tt)) (fetched, mem) ttranslate2 ->
  range_contains base size pa1 W2 = true ->
  pmp_check (csr_pmp cs) priv pa1 W2 AccFetch = true ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (lo_hit = true -> exists halfword, icache_lookup_half (hart_icache h) pa1 = Some halfword) ->
  (pmp_check (csr_pmp cs) priv pa2 W2 AccFetch = false \/
    pma_check_access cfg pa2 W2 AccFetch false false = None) ->
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault hi tlb2) /\
  bus_txns_step bus txns ram ram /\
  exists final_regs trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error context) (final_regs, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) hi /\
    R_hart (set_tlb h tlb2) final_regs /\
    R_scalar_direct_translation_cache tlb2 final_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final_regs = ST.register_lookup r s).
Proof.
  intros board cfg pc hi cs priv base size bus mem lo txns context Hsize
    Hrel Hrel1 Hrel2 Hcache1 Hcache2 Hframe1 Hframe2 Hcontrols Hlegal Hrem HC Hbase
    Hlow Hhigh Hlow_bus Hhigh_bus Htranslate1 Htranslate2 Hrange1 Hpmp1 Hcoherent Hhit1 Hdenial.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Hlow_align & Hhigh_align).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s low_regs Hframe1 Hcontrols)
    as Hcontrols1.
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size low_regs fetched Hframe2 Hcontrols1)
    as Hcontrols2.
  destruct (scalar_exact_board_coherent_half_fetch ram_size h s low_regs rom ram pc pc
    (hart_icache h) pa1 tlb1 low_walk lo_hit ttranslate1 Hsize Hrel Hrel1 Hcache1 Hframe1
    (scalar_exact_board_sv39_pma _ _ Hcontrols1) (scalar_exact_board_sv39_htif _ _ Hcontrols1)
    Hlegal Hlow_align Hlow Hlow_bus Htranslate1 Hrange1 Hpmp1 Hcoherent Hhit1)
    as (Hsrc_low & Hbus_low & _ & t_low & Hfetch_low & Hlow_rel & Hlow_cache & Hlow_frame).
  assert (Hphysical : Z.rem (bv_unsigned pa2) 2 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa2 W2).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hdenied : pmp_check (csr_pmp cs) priv pa2 W2 AccFetch = false \/
      sail_fetch_pma_denied fetched pa2 2).
  { destruct Hdenial as [Hpmp|Hpma]; [now left|right].
    apply (proj1 (scalar_exact_board_fetch_pma_denial_iff ram_size fetched pa2 W2 Hsize
      (scalar_exact_board_sv39_pma _ _ Hcontrols2))).
    exact Hpma. }
  destruct (sail_scalar_ifetch2_protection_denied board cs fetched rom ram pa2 priv
    (R_hart_pmp _ _ Hrel2) Hlegal Hphysical Hdenied) as [t_read Hread].
  assert (Hpriv1 : ST.register_lookup sail_priv_reg low_regs = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel1).
  assert (Hpriv2 : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel2).
  destruct (sail_fetch_bytes_early_access_fault board mem low_regs fetched priv pc hi pa2
    2 ST.PBMT_PMA ttranslate2 t_read Hpriv1 Hpriv2 Htranslate2 Hread)
    as [t_high Hfetch_high].
  assert (Hword : bv_extract 0 2 lo = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc1 : ST.register_lookup sail_pc_reg low_regs = sail_pc s).
  { rewrite Hpc. exact (eq_sym (R_hart_pc _ _ Hrel1)). }
  assert (Hrem' : Z.rem (bv_unsigned (sail_pc s)) 4 = 2) by now rewrite Hpc.
  assert (Hlo : sail_run (sail_scalar_physical_effects board)
    (Sail.fetch_bytes (sail_pc s) (sail_pc s) 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) lo) (low_regs, mem) t_low).
  { rewrite Hpc. exact Hfetch_low. }
  assert (Hhi : sail_run (sail_scalar_physical_effects board)
    (Sail.fetch_bytes (sail_pc s) (@add_vec_int 64 (sail_pc s) 2) 2)
    (low_regs, mem) (ST.FetchBytes_Exception (width := 2) context) (fetched, mem) t_high).
  { rewrite Hpc, sail_scalar_address_offset. exact Hfetch_high. }
  destruct (sail_scalar_fetch_halfword_base board mem s low_regs fetched lo
    (ST.FetchBytes_Exception (width := 2) context) t_low t_high
    Hrem' HC Hword Hpc1 Hlo Hhi) as (trace & Hfetch).
  split.
  { unfold txns. eapply Fetch_HiFault; [exact Hbit|exact Hsrc_low|exact Hbase|].
    apply FetchHalf_PmpPmaFault with (pa := pa2); [exact Hhigh|exact Hdenial]. }
  split; [unfold txns; eapply bus_txns_step_append; eassumption|].
  exists fetched, trace. split; [exact Hfetch|]. split; [reflexivity|].
  split; [exact Hrel2|]. split; [exact Hcache2|].
  intros r Hneq. now rewrite Hframe2, Hframe1.
Qed.
