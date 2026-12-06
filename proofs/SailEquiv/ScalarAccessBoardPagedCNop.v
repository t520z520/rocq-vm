(** * Sv39 C.NOP fetch and retirement at the scalar board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  RamChunks ScalarAccessSourceBoardMacro
  BareFetch ScalarAccessBoardCNopFromEncoded ScalarAccessBoardCNop
  ScalarAccessBoardBoundary ScalarAccessSourceRamTrace
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull SailBoardInputs
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessUpdateMip ScalarAccessBoardRvcIntWrite RvcDecode JumpAlignment ClockBridge.

Import ListNotations.
Open Scope Z_scope.

(** The aligned Sv39 case uses a single W4 source translation/PMP check. The
    compressed fetch bridge splits that physical word into its low C.NOP
    halfword for generated Sail F_RVC, while retaining the two-byte retired
    source length. *)
Theorem scalar_sail_board_paged_c_nop_macro `{FloatOps}
    ram_size sys h s step_no pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let pc := hart_pc h in
  let s_irq := sail_mip_before_callback s in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let lo := ram_half ram pa in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf
    (retire_to (write_xreg h_read rvc_x0 (Z_to_bv 64 0)) (bv_add_Z pc 2)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  lo = scalar_board_c_nop_half ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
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
  intros board cfg irqs mtime rom ram cs priv pc s_irq bus lo ic txns h_read h_final
    sys_final Hsize Hboundary Hpaging Hsatp HS HC Hwait Hnone Hlegal Hactive Halign
    Hencoding Htranslate Hwalk Hrange Hpmp Hcy Hir.
  eapply (scalar_sail_board_c_nop_macro_from_encoded_halfword
    ram_size sys h s step_no pa tlb' walk).
  - exact Hsize.
  - exact Hboundary.
  - exact Hpaging.
  - exact Hsatp.
  - exact HS.
  - exact HC.
  - exact Hwait.
  - exact Hnone.
  - exact Hlegal.
  - exact Hencoding.
  - exact Htranslate.
  - exact Hwalk.
  - unfold scalar_rvc_fetch_permitted. left. repeat split; assumption.
  - exact Hcy.
  - exact Hir.
Qed.
