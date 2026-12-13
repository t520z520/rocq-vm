(** * Encoded FSGNJ instructions on the Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge
  ClockBridge FenceEquiv SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile
  IrqEquivUpdateFull RamChunks BareFetch MemComposition ScalarAccessDirectTranslationCache
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardTranslationProfile ScalarAccessPaging
  ScalarAccessBoardBareFetch ScalarAccessBoardPagedFetchFromSource
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessFpSignState ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessBoardFpSign.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_fp_sign_encoded_low_two fmt op rd rs1 rs2 :
  bv_extract 0 2 (encode_fp_sign fmt op rd rs1 rs2) = Z_to_bv 2 3.
Proof.
  set (raw := encode_fp_sign fmt op rd rs1 rs2).
  pose proof (MemComposition.bv_extract_extract 0 2 0 7 32 raw ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 0 7 raw) = bv_extract 0 2 raw) in H.
  rewrite <- H. unfold raw. rewrite encode_fp_sign_opcode.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Local Lemma scalar_fp_sign_encoded_misa h s :
  R_hart h s ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_misa_reg s)) ('b"1") = true /\
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_misa_reg s)) ('b"1") = true /\
  @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_misa_reg s)) ('b"1") = true.
Proof.
  intros Hrel Hmisa.
  rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)), Hmisa.
  repeat split; reflexivity.
Qed.

(** The word determines both decoder results. The actual generated decode
    runs on the fetched state, where floating-point enable is read. *)
Theorem scalar_sail_board_fp_sign_macro_from_encoded_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (fmt : FpWidth) (op : FpSgnjOp)
    rd rs1 rs2 tlb' ic txns :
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
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_freg h_read rd value) (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  csr_misa cs = rva20s64_misa ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fp_enabled cs = true ->
  raw = encode_fp_sign fmt op rd rs1 rs2 ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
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
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv value h_read h_final sys_final
    Hboundary Hmisa Hwait Hnone Hfs Hraw Hfetch Htrace Hcycle Hretire.
  destruct (scalar_fp_sign_encoded_misa h s
    (scalar_boundary_hart_related _ _ _ Hboundary) Hmisa) as (HS & _ & _).
  refine (scalar_sail_board_fp_sign_macro_from_fetch ram_size sys h s step_no
    raw fmt op rd rs1 rs2 tlb' ic txns Hboundary HS Hwait Hnone Hfs _ Htrace Hcycle Hretire).
  intros sampled Hsample Hcache Hcontrols _.
  destruct (Hfetch sampled Hsample Hcache Hcontrols) as (Hsource & Hbus &
    fetched & tf & Hgenerated & Hcache' & Hframe).
  change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic)) in Hsource.
  assert (Hsource_decode : decode32 raw = Some (I_FSgnj fmt op rd rs1 rs2)).
  { rewrite Hraw. apply vm_decode_fp_sign. }
  rewrite Hsource_decode in Hsource.
  split; [exact Hsource|]. split; [exact Hbus|].
  pose proof (R_hart_frame_tlb h sampled fetched Hsample Hframe) as Hfetched.
  destruct (scalar_fp_sign_encoded_misa h fetched Hfetched Hmisa) as (_ & HF & HD).
  destruct (sail_decode_fp_sign_agrees reject_effects h fetched fmt op rd rs1 rs2
    Hfetched Hfs HF (fun _ => HD)) as (td & Hdecode).
  exists fetched, tf, td. split; [exact Hgenerated|]. split; [exact Hcache'|].
  split; [exact Hframe|].
  change (sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched (scalar_fp_sign_instr fmt op rd rs1 rs2) fetched td).
  now rewrite Hraw.
Qed.

(** An aligned Bare RAM fetch reads the encoded sign operation as two halfwords. *)
Theorem scalar_sail_board_bare_fp_sign_macro `{FloatOps} ram_size sys h s step_no
    (fmt : FpWidth) (op : FpSgnjOp) (rd rs1 rs2 : freg_id) :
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
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_freg h_read rd value) (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  fp_enabled (hart_csr h) = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = encode_fp_sign fmt op rd rs1 rs2 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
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
  intros board cfg irqs mtime rom ram pc raw hi tlb' ic txns s_irq handle mem bus value h_read
    h_final sys_final Hsize Hboundary Hmisa Hfs Hwait Hnone Hprofile Hsatp Hbare Halign Hraw
    Hrange Hpmp Hlegal Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3)
    by (rewrite Hraw; apply scalar_fp_sign_encoded_low_two).
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat first [apply scalar_ram_read_txn_success | constructor]. }
  refine (scalar_sail_board_fp_sign_macro_from_encoded_fetch ram_size sys h s step_no raw
    fmt op rd rs1 rs2 tlb' ic txns Hboundary Hmisa Hwait Hnone Hfs Hraw _ Htrace Hcycle Hretire).
  intros sampled Hsample Hcache Hcontrols.
  destruct Hcontrols as [Hpma Hhtif _ _ _].
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram Hsize Hsample
    (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
    Hbare Halign Hword Hrange Hpmp Hlegal Hpma Hhtif)
    as (Hsource & Hbus & tf & Hfetch).
  split; [exact Hsource|]. split; [exact Hbus|].
  exists sampled, tf. split; [exact Hfetch|]. split; [exact Hcache|].
  intros r _. reflexivity.
Qed.

(** After matched Sv39 translation, the low translated physical address
    determines the decoder input and both instruction halfword reads. *)
Theorem scalar_sail_board_paged_fp_sign_macro `{FloatOps}
    ram_size sys h s step_no (fmt : FpWidth) (op : FpSgnjOp) (rd rs1 rs2 : freg_id) pa tlb' walk :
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
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_freg h_read rd value) (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  fp_enabled (hart_csr h) = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  raw = encode_fp_sign fmt op rd rs1 rs2 ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw hi ic txns value h_read
    h_final sys_final Hsize Hboundary Hpaging Hsatp Hmisa Hfs Hwait Hnone Hlegal Hactive Halign
    Hraw Htrans Hwalk Hrange Hpmp Hcycle Hretire.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3)
    by (rewrite Hraw; apply scalar_fp_sign_encoded_low_two).
  refine (scalar_sail_board_fp_sign_macro_from_encoded_fetch ram_size sys h s step_no raw
    fmt op rd rs1 rs2 tlb' ic txns Hboundary Hmisa Hwait Hnone Hfs Hraw _ _ Hcycle Hretire).
  - intros sampled Hsample Hcache Hcontrols.
    destruct (scalar_sail_board_paged_fetch32_from_source ram_size 0 h sampled rom ram pa tlb' walk
      Hsize Hsample Hcache Hpaging Hsatp Hcontrols Hlegal Hactive Halign Hword Htrans Hwalk Hrange Hpmp)
      as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, tf. now split; [|split].
  - unfold txns. repeat rewrite Forall_app. repeat split;
      try (constructor; [apply scalar_ram_read_txn_success|constructor]).
    eapply scalar_direct_success_translation_load_store_trace; eassumption.
Qed.
