(** * Encoded Zba register operations on the Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart IntArith Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv XRegBridge PCBridge ClockBridge
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  RamChunks BareFetch Bitfield BExtEquiv_Zba ScalarAccessZbaDecode ScalarAccessZbaDecodeUw
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessBoardIntWrite ScalarAccessBoardBareIntWrite
  ScalarAccessBoardPagedIntWrite ScalarAccessBoardZba
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Definition zba_decoded_register (uw : bool) shift rs1 rs2 rd : ST.instruction :=
  if uw
  then ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)
  else ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift).

Local Lemma zba_decoded_register_agrees (uw : bool) shift op rs1 rs2 rd :
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  R_scalar_zba_register rs1 rs2 rd op (zba_decoded_register uw shift rs1 rs2 rd).
Proof.
  destruct uw; intro Hkind.
  - exact (@ScalarZbaRegisterUW rs1 rs2 rd shift op Hkind).
  - exact (@ScalarZbaRegister rs1 rs2 rd shift op Hkind).
Qed.

Local Lemma encode_zba_register_low_two uw shift rs1 rs2 rd :
  bv_extract 0 2 (encode_zba_register uw shift rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_zba_register.
  rewrite (extract_concat_low 7%N 25%N) by lia.
  rewrite (extract_concat_low 5%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  destruct uw; apply bv_eq; reflexivity.
Qed.

Local Lemma zba_register_source_retires `{FloatOps} cfg irqs mtime h
    raw op rs1 rs2 rd tlb' ic txns :
  let value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Bitmanip op rd rs1 rs2)) tlb' ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros value h_read Hwait Hnone Hfetch.
  eapply StepUsing_IntALU; [exact Hwait | exact Hnone | exact Hfetch |].
  right. right. right. right. right. right. left.
  exists op, rs1, rs2. split; reflexivity.
Qed.

(** The RAM word determines both decoder results. Both halves of the
    instruction use the actual Bare RAM fetch. *)
Theorem scalar_sail_board_bare_zba_register_macro `{FloatOps} ram_size sys h s step_no
    (uw : bool) shift op (rs1 rs2 rd : reg_id) :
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
  let value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd value) (bv_add_Z pc 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  raw = encode_zba_register uw shift rs1 rs2 rd ->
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
    h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hkind Hraw
    Hrange Hpmp Hlegal Hcycle Hretire.
  set (ins := zba_decoded_register uw shift rs1 rs2 rd).
  pose proof (zba_decoded_register_agrees uw shift op rs1 rs2 rd Hkind) as Hinstruction.
  destruct (zba_register_decoders_agree uw shift op rs1 rs2 rd Hkind) as [Hsource Hdecode].
  rewrite <- Hraw in Hsource, Hdecode.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3)
    by (rewrite Hraw; apply encode_zba_register_low_two).
  assert (Htrace : Forall scalar_ram_load_store_success txns).
  { unfold txns. repeat first [apply scalar_ram_read_txn_success | constructor]. }
  assert (Hsail_decode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched ins fetched trace).
  { intros fetched _. rewrite Hdecode. eexists. constructor. }
  refine (scalar_sail_board_bare_int_write_macro ram_size sys h s step_no
    (I_Bitmanip op rd rs1 rs2) ins rd value Hsize Hboundary HS Hwait Hnone
    Hprofile Hsatp Hbare Halign Hword Hrange Hpmp Hlegal Hsource Htrace Hsail_decode
    _ _ _ Hcycle Hretire).
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    exact (scalar_sail_base_write_active board mem s sampled fetched result step_no raw
      ins td tf te Hsail_decode Hmisa Hlanding Hdispatch Hfetch Hexec).
  - intros body Hx.
    exact (sail_scalar_execute_zba_register reject_effects h body rs1 rs2 rd op ins Hinstruction Hx).
  - exact (zba_register_source_retires cfg irqs mtime h raw op rs1 rs2 rd tlb' ic txns Hwait Hnone).
Qed.

(** After matched Sv39 translation, the low translated physical address
    determines the decoder input and both instruction halfword reads. *)
Theorem scalar_sail_board_paged_zba_register_macro `{FloatOps}
    ram_size sys h s step_no (uw : bool) shift op (rs1 rs2 rd : reg_id) pa tlb' walk :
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
  let value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)) [] in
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
  (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) ->
  raw = encode_zba_register uw shift rs1 rs2 rd ->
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
    h_final sys_final Hsize Hboundary Hpaging Hsatp HS Hwait Hnone Hlegal Hactive Halign Hkind
    Hraw Htrans Hwalk Hrange Hpmp Hcycle Hretire.
  set (ins := zba_decoded_register uw shift rs1 rs2 rd).
  pose proof (zba_decoded_register_agrees uw shift op rs1 rs2 rd Hkind) as Hinstruction.
  destruct (zba_register_decoders_agree uw shift op rs1 rs2 rd Hkind) as [Hsource Hdecode].
  rewrite <- Hraw in Hsource, Hdecode.
  assert (Hword : bv_extract 0 2 raw = Z_to_bv 2 3)
    by (rewrite Hraw; apply encode_zba_register_low_two).
  refine (scalar_sail_board_paged_int_write_macro ram_size sys h s step_no
    (I_Bitmanip op rd rs1 rs2) ins rd value pa tlb' walk Hsize Hboundary Hpaging Hsatp HS
    Hwait Hnone Hlegal Hactive Halign Hword Hsource _ _ _ Htrans Hwalk Hrange Hpmp Hcycle Hretire).
  - intros fetched _.
    change (exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched ins fetched trace).
    rewrite Hdecode. eexists. constructor.
  - intros body Hx.
    exact (sail_scalar_execute_zba_register reject_effects h body rs1 rs2 rd op ins Hinstruction Hx).
  - exact (zba_register_source_retires cfg irqs mtime h raw op rs1 rs2 rd tlb' ic txns Hwait Hnone).
Qed.
