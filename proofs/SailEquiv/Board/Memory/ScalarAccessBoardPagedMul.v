(** * Paged multiplication retirement on the scalar Sail board *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch
  MulEquiv_Decode MulEquiv_DecodeFull MulEquiv_Macro Bitfield IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardPagedIntWrite ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Definition encode_board_mul (c : DecodedMul) rd : word32 :=
  match c with
  | DMul _ op rs1 rs2 => encode_mul op rs1 rs2 rd
  | DMulW rs1 rs2 => encode_mulw rs1 rs2 rd
  end.

Local Lemma board_mul_decode_source c rd :
  mul_decoded_ok c ->
  decode32 (encode_board_mul c rd) = Some (vm_mul_instr c rd).
Proof.
  destruct c; cbn [mul_decoded_ok encode_board_mul vm_mul_instr]; intro Hvalid.
  - now apply vm_decode_mul.
  - apply vm_decode_mulw.
Qed.

Local Lemma board_mul_encoding_low c rd :
  bv_extract 0 2 (encode_board_mul c rd) = Z_to_bv 2 3.
Proof.
  destruct c; cbn [encode_board_mul]; unfold encode_mul, encode_mulw;
    rewrite (extract_concat_low 7 25), (extract_concat_low 5 20),
      (extract_concat_low 5 15), (extract_concat_low 3 12), (extract_concat_low 5 7) by lia;
    apply bv_eq; reflexivity.
Qed.

Local Lemma board_mul_decode_sail c rd s :
  mul_decoded_ok c ->
  @eq_vec 1 (Sail._get_Misa_M (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode (encode_board_mul c rd))
    s (sail_mul c rd) s trace.
Proof.
  intros Hvalid Hmisa.
  destruct c as [op m rs1 rs2|rs1 rs2];
    cbn [mul_decoded_ok encode_board_mul sail_mul] in *.
  - destruct (sail_decode_mul_run m op rs1 rs2 rd s Hvalid Hmisa) as (trace & Hrun & _).
    now exists trace.
  - destruct (sail_decode_mulw_run rs1 rs2 rd s Hmisa) as (trace & Hrun & _).
    now exists trace.
Qed.

Theorem scalar_sail_board_paged_mul_macro `{FloatOps} ram_size sys h s step_no
    (c : DecodedMul) rd pa tlb' walk :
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
  let h_final := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb') ic) rd (mul_value c h))
    (bv_add_Z (hart_pc h) 4)) [] in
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
  raw = encode_board_mul c rd ->
  mul_decoded_ok c ->
  @eq_vec 1 (Sail._get_Misa_M (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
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
    Hvalid Hm Htrans Hwalk Hrange Hpmp Hcy Hir.
  pose proof (board_mul_decode_source c rd Hvalid) as Hvm_decode.
  pose proof (board_mul_encoding_low c rd) as Hword.
  rewrite <- Hraw in Hvm_decode, Hword.
  eapply (scalar_sail_board_paged_int_write_macro ram_size sys h s step_no
    (vm_mul_instr c rd) (sail_mul c rd) rd (mul_value c h) pa tlb' walk
    Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign Hword Hvm_decode);
    try eassumption.
  - intros fetched Hmisa.
    change (exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_mul c rd) fetched trace).
    rewrite Hraw. apply board_mul_decode_sail; [exact Hvalid|now rewrite Hmisa].
  - intros body Hx. now apply execute_mul_body.
  - intro Hfetch. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch|].
    destruct c; cbn [vm_mul_instr mul_value].
    + right; right; right; right; left. do 3 eexists. now split.
    + right; right; right; right; right; left. do 3 eexists. now split.
Qed.
