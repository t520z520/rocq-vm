(** * Paged base integer retirement with the actual board fetch and clock *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch DecodedBaseALU
  RvcBaseHalfwordFamilies IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardPagedIntWrite ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_base_alu_macro `{FloatOps} ram_size sys h s step_no
    c rd pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let raw := ram_word32 ram pa in
  let hi := bv_add_Z pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa (ram_half ram pa))
    hi (ram_half ram hi) in
  let txns := (walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (hi, W2)] in
  let h_final := set_sbuf (retire_base_alu h c rd tlb' ic 4) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = encode_base_alu c rd ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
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
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic txns h_final
    sys_final Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign Hraw
    Htrans Hwalk Hrange Hpmp Hcy Hir.
  destruct (encode_base_alu_decode c rd) as [Hvm_decode Hsail_decode].
  rewrite <- Hraw in Hvm_decode, Hsail_decode.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3) by (rewrite Hraw; apply encode_base_alu_low_two).
  eapply (scalar_sail_board_paged_int_write_macro ram_size sys h s step_no
    (vm_base_alu c rd) (sail_base_alu c rd) rd (base_alu_value c h) pa tlb' walk
    Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign Hword Hvm_decode);
    try eassumption.
  - intros fetched _. exists [].
    change (sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_base_alu c rd) fetched []).
    rewrite Hsail_decode. constructor.
  - intros body. apply execute_base_alu_body.
  - intro Hfetch. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch|].
    destruct c; cbn [vm_base_alu base_alu_value].
    + left. do 3 eexists. now split.
    + right; left. do 3 eexists. now split.
    + right; right; right; left. do 3 eexists. now split.
    + left. do 3 eexists. now split.
    + right; right; left. do 3 eexists. now split.
    + right; right; left. do 3 eexists. now split.
Qed.
