(** * Encoded precision conversion through actual board fetch and retirement *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro SailPostlude
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge
  ClockBridge FenceEquiv SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile
  IrqEquivUpdateFull RamChunks BareFetch MemComposition ScalarAccessDirectTranslationCache
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardTranslationProfile ScalarAccessPaging
  ScalarAccessBoardBareFetch ScalarAccessBoardPagedFetchFromSource ScalarPagingProfilePreservation
  SatpModePreservation Sv39EquivPmpScan ScalarAccessFpSignDecode
  ScalarAccessFpSignEncoding
  ScalarAccessFpBinaryState ScalarAccessFpCvtToFEncoding ScalarAccessFpPrecisionDecode
  ScalarAccessBoardFpCvtToF
  ScalarAccessBoardFpSignEncoded.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

(** The prefix proof and the actual generated haveSingleFPU guard discharge
    the decoded-instruction premise of the precision-conversion macro. *)
Theorem scalar_sail_board_fp_precision_macro_from_encoded_fetch
    ram_size sys h s step_no (raw : word32) (fmt : FpWidth) (rm_in : ST.rounding_mode) (rm : RoundingMode)
    (rd rs1 : freg_id) tlb' ic txns :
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
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtFF fmt raw_rm rd rs1 in
  let h_read := set_icache (set_tlb h tlb') ic in
  R_scalar_board_boundary sys h s ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  raw = encode_fp_f2f fmt rm_in rd rs1 ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_arith_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus raw_rm source_insn h_read
    Hboundary Hmisa Hwait Hnone Hfs Hrm Hraw Hfetch Htrace Hcycle Hretire.
  pose proof (ScalarAccessBoardFpSignEncoded.scalar_fp_sign_encoded_misa h s
    (scalar_boundary_hart_related _ _ _ Hboundary) Hmisa) as (HS & HF & HD).
  assert (Hsource_decode : decode32 raw = Some source_insn).
  { rewrite Hraw. apply vm_decode_fp_f2f. }
  eapply (scalar_sail_board_fp_f2f_macro_from_fetch ram_size sys h s step_no
    raw fmt rm_in rm rd rs1 tlb' ic txns Hboundary HS Hwait Hnone Hfs Hrm);
    [|exact Htrace|exact Hcycle|exact Hretire].
  - intros sampled Hsample Hcache Hcontrols Hmisa_sample.
    destruct (Hfetch sampled Hsample Hcache Hcontrols Hmisa_sample)
      as (Hsource & Hbus & fetched & tf & Hgenerated & Hcache' & Hframe).
    rewrite Hsource_decode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    pose proof (R_hart_frame_tlb h sampled fetched Hsample Hframe) as Hfetched.
    assert (Hfetch_misa : ST.register_lookup sail_r_misa fetched =
        ST.register_lookup sail_r_misa s).
    { rewrite Hframe by discriminate. exact Hmisa_sample. }
    assert (HFfetched : @eq_vec 1
        (Sail._get_Misa_F (ST.register_lookup sail_r_misa fetched)) ('b"1") = true)
      by now rewrite Hfetch_misa.
    assert (HDfetched : @eq_vec 1
        (Sail._get_Misa_D (ST.register_lookup sail_r_misa fetched)) ('b"1") = true)
      by now rewrite Hfetch_misa.
    destruct (scalar_fp_sign_guard_runs reject_effects h fetched Fp64
      Hfetched Hfs HFfetched (fun _ => HDfetched)) as (tg & Hguard).
    unfold scalar_fp_sign_guard, ST.Defs.and_boolM in Hguard.
    destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hguard)
      as (enabled & middle & prefix & tail & Hdouble & Htail & _).
    destruct enabled; cbn beta iota in Htail; inversion Htail; subst.
    destruct (sail_decode_fp_precision_from_double_guard reject_effects fetched
      fmt rm_in rd rs1 prefix Hdouble) as (td & Hdecode).
    exists fetched, tf, td. split; [exact Hgenerated|]. split; [exact Hcache'|].
    split; [exact Hframe|exact Hdecode].
Qed.

Local Lemma scalar_fp_precision_encoded_low_two fmt rm rd rs1 :
  bv_extract 0 2 (encode_fp_f2f fmt rm rd rs1) = Z_to_bv 2 3.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 0 7 32
    (encode_fp_f2f fmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 0 7 (encode_fp_f2f fmt rm rd rs1)) =
    bv_extract 0 2 (encode_fp_f2f fmt rm rd rs1)) in H.
  rewrite <- H. unfold encode_fp_f2f.
  rewrite ScalarAccessFpCvtToFEncoding.encode_fp_to_f_opcode. apply bv_eq. vm_compute. reflexivity.
Qed.

(** The aligned Bare entry obtains the exact encoded word from RAM and then
    uses the real generated fetch and decoder runs above. *)
Theorem scalar_sail_board_bare_fp_precision_macro
    ram_size sys h s step_no (fmt : FpWidth) (rm_in : ST.rounding_mode) (rm : RoundingMode)
    (rd rs1 : freg_id) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let hi := bv_add_Z pc 2 in
  let tlb' := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtFF fmt raw_rm rd rs1 in
  let h_read := set_icache (set_tlb h tlb') ic in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  fp_enabled (hart_csr h) = true ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = encode_fp_f2f fmt rm_in rd rs1 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_arith_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram pc raw hi tlb' ic txns s_irq handle mem bus raw_rm
    source_insn h_read Hsize Hboundary Hmisa Hfs Hrm Hwait Hnone Hprofile Hsatp Hbare
    Halign Hraw Hrange Hpmp Hlegal Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply scalar_fp_precision_encoded_low_two. }
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat first [apply scalar_ram_read_txn_success | constructor]. }
  refine (scalar_sail_board_fp_precision_macro_from_encoded_fetch ram_size sys h s step_no
    raw fmt rm_in rm rd rs1 tlb' ic txns Hboundary Hmisa Hwait Hnone Hfs Hrm Hraw _ Htrace Hcycle Hretire).
  intros sampled Hsample Hcache Hcontrols Hmisa_sample.
  destruct Hcontrols as [Hpma Hhtif _ _ _].
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram Hsize Hsample
    (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
    Hbare Halign Hword Hrange Hpmp Hlegal Hpma Hhtif)
    as (Hsource & Hbus & tf & Hfetch).
  split; [|split].
  - change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
    exact Hsource.
  - exact Hbus.
  - exists sampled, tf. split; [exact Hfetch|]. split; [exact Hcache|].
    intros r _. reflexivity.
Qed.

(** The Sv39 entry builds the encoded word from the translated physical RAM
    fetch, including the low instruction read and any page-walk trace. *)
Theorem scalar_sail_board_paged_fp_precision_macro
    ram_size sys h s step_no (fmt : FpWidth) (rm_in : ST.rounding_mode) (rm : RoundingMode)
    (rd rs1 : freg_id) pa tlb' walk :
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
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtFF fmt raw_rm rd rs1 in
  let h_read := set_icache (set_tlb h tlb') ic in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  csr_misa cs = rva20s64_misa ->
  fp_enabled cs = true ->
  resolve_rm raw_rm (csr_fcsr cs) = Some rm ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = encode_fp_f2f fmt rm_in rd rs1 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_arith_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic txns raw_rm
    source_insn h_read Hsize Hboundary Hprofile Hsatp Hmisa Hfs Hrm Hwait Hnone Hlegal
    Hactive Halign Hraw Htrans Hwalk Hrange Hpmp Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply scalar_fp_precision_encoded_low_two. }
  refine (scalar_sail_board_fp_precision_macro_from_encoded_fetch ram_size sys h s step_no
    raw fmt rm_in rm rd rs1 tlb' ic txns Hboundary Hmisa Hwait Hnone Hfs Hrm Hraw _ _ Hcycle Hretire).
  - intros sampled Hsample Hcache Hcontrols Hmisa_sample.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram pa tlb' walk
      Hsize Hsample Hcache Hprofile Hsatp Hcontrols Hlegal Hactive Halign Hword Htrans Hwalk Hrange Hpmp)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    split; [|split].
    + change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
      exact Hsource.
    + exact Hbus.
    + exists fetched, tf. split; [exact Hfetch|]. split; [exact Hcache'|].
      exact Hframe.
  - unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption.
Qed.
