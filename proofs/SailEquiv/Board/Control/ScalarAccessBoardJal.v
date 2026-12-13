(** * JAL specialization of the shared scalar Sail board jump proof *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge XRegBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ExecEquiv_Branch DecodeEquiv_Jump JumpComposition JumpAlignment Bitfield
  ScalarAccessBoardJumpLink ScalarAccessJalBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** A successful base fetch starts at an even PC. The encoded immediate
    forces its own low bit to zero, including after sign extension. *)
Local Lemma scalar_jal_target_even h (imm20 : bv 20) :
  bv_bit (hart_pc h) 0 = false ->
  @access_vec_dec 64 (jump_target h (bv_concat 21 imm20 (Z_to_bv 1 0))) 0 =
    Z_to_bv 1 0.
Proof.
  intro Hpc.
  assert (Hpc' : bv_wrap 1 (bv_unsigned (hart_pc h)) = 0).
  { change (bv_unsigned (hart_pc h) mod 2 = 0).
    change (Z.testbit (bv_unsigned (hart_pc h)) 0 = false) in Hpc.
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned (hart_pc h)) 1 0) in Hpc by lia.
    change (Z.testbit (bv_unsigned (hart_pc h) mod 2) 0 = false) in Hpc.
    pose proof (Z.mod_pos_bound (bv_unsigned (hart_pc h)) 2 ltac:(lia)) as Hbound.
    destruct (Z.eq_dec (bv_unsigned (hart_pc h) mod 2) 0) as [Hzero|Hnonzero].
    - exact Hzero.
    - assert (Hone : bv_unsigned (hart_pc h) mod 2 = 1) by lia.
      rewrite Hone in Hpc. discriminate. }
  set (imm := bv_concat 21 imm20 (Z_to_bv 1 0)).
  assert (Himm : bv_wrap 1 (bv_unsigned imm) = 0).
  { unfold imm. rewrite (concat_unsigned_add 20 1).
    change ((bv_unsigned imm20 * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed imm) = 0).
  { unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 21) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Himm. }
  change (bv_extract 0 1 (jump_target h imm) = Z_to_bv 1 0).
  unfold jump_target, sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Local Lemma scalar_sail_jal_run_matching_target board mem h s start (imm20 : bv 20) (rd : reg_id) :
  let imm := bv_concat 21 imm20 (Z_to_bv 1 0) in
  let dst := jump_target h imm in
  let link := bv_add_Z (hart_pc h) 4 in
  R_hart h s ->
  sail_nextpc s = link ->
  ST.register_lookup sail_r_misa s = ST.register_lookup sail_r_misa start ->
  bv_bit (hart_pc h) 0 = false ->
  (aligned_jump dst \/ sail_misa_c_enabled start) ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.JAL (imm, ST.Regidx rd))) (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (put_sail_nextpc s dst) rd link, mem) trace.
Proof.
  intros imm dst link Hrel Hnext Hmisa Hpc Htarget.
  assert (Hsafety : aligned_jump dst \/
    @access_vec_dec 64 dst 0 = Z_to_bv 1 0 /\ sail_misa_c_enabled s).
  { destruct Htarget as [Hword | Hc]; [now left|].
    right. split.
    - unfold dst, imm. now apply scalar_jal_target_even.
    - unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in Hc |- *.
      change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
      now rewrite Hmisa. }
  destruct (sail_scalar_jal_body board mem h s imm20 rd 4 Hrel Hnext Hsafety)
    as (_ & _ & Hexecute & _). exact Hexecute.
Qed.

(** The link comes from the real active decoded path at PC + 4 while the
    retired PC is the signed target computed by the same generated JAL. *)
Theorem scalar_sail_board_jal_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (imm20 : bv 20) (rd : reg_id) tlb' ic txns :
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
  let raw := encode_jal imm20 rd in
  let imm := bv_concat 21 imm20 (Z_to_bv 1 0) in
  let sail_insn := ST.JAL (imm, ST.Regidx rd) in
  let link := bv_add_Z (hart_pc h) 4 in
  let next_pc := jump_target h imm in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd link in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (aligned_jump next_pc \/ sail_misa_c_enabled s) ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_JAL rd (sext64 imm))) tlb' ic) /\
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
    R_scalar_board_boundary sys_final h_final final /\
    sail_pc final = next_pc /\
    sail_xread final rd = if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else link.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw imm sail_insn link
    next_pc h_read h_write retired h_final sys_final Hboundary HS Hwait Hnone Hsafe Hfetch
    Htrace Hcycle Hretire.
  assert (Hsource : (exists delta, I_JAL rd (sext64 imm) = I_JAL rd delta /\
    next_pc = bv_add (hart_pc h) delta) \/ (exists rs1 delta,
      I_JAL rd (sext64 imm) = I_JALR rd rs1 delta /\
      next_pc = bv_and (bv_add (read_xreg h rs1) delta) (bv_not (Z_to_bv 64 1)))).
  { left. exists (sext64 imm). split; reflexivity. }
  destruct (jump_decode_agrees_jal imm20 rd) as (_ & Hdecode).
  apply (scalar_sail_board_jump_link_macro_from_fetch ram_size sys h s step_no
    raw (I_JAL rd (sext64 imm)) sail_insn rd next_pc tlb' ic txns Hboundary HS Hwait Hnone
    Hsource Hdecode); try assumption.
  intros initial Hrelated Hnext Hmisa Heven.
  exact (scalar_sail_jal_run_matching_target board mem h_read initial s imm20 rd Hrelated
    Hnext Hmisa Heven Hsafe).
Qed.

(** In Bare mode the two successful source fetch transactions and the
    generated 32-bit fetch are obtained from the supplied RAM image. *)
Theorem scalar_sail_board_bare_jal_macro `{FloatOps} ram_size sys h s step_no
    (imm20 : bv 20) (rd : reg_id) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let raw := encode_jal imm20 rd in
  let imm := bv_concat 21 imm20 (Z_to_bv 1 0) in
  let link := bv_add_Z pc 4 in
  let next_pc := jump_target h imm in
  let h_read := set_icache (set_tlb h (hart_tlb h)) ic in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd link) next_pc) [] in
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
  ram_word32 ram pc = raw ->
  (aligned_jump next_pc \/ sail_misa_c_enabled s) ->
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
    R_scalar_board_boundary sys_final h_final final /\
    sail_pc final = next_pc /\
    sail_xread final rd = if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else link.
Proof.
  intros board cfg irqs mtime rom ram pc hi txns s_irq handle mem bus ic raw imm link next_pc
    h_read h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hraw
    Hsafe Hrange Hpmp Hlegal Hcycle Hretire.
  assert (Hsource : (exists delta, I_JAL rd (sext64 imm) = I_JAL rd delta /\
    next_pc = bv_add pc delta) \/ (exists rs1 delta,
      I_JAL rd (sext64 imm) = I_JALR rd rs1 delta /\
      next_pc = bv_and (bv_add (read_xreg h rs1) delta) (bv_not (Z_to_bv 64 1)))).
  { left. exists (sext64 imm). split; reflexivity. }
  destruct (jump_decode_agrees_jal imm20 rd) as (Hdecode_source & Hdecode_sail).
  apply (scalar_sail_board_bare_jump_link_macro ram_size sys h s step_no raw
    (I_JAL rd (sext64 imm)) (ST.JAL (imm, ST.Regidx rd)) rd next_pc
    Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare Halign Hraw
    (encode_jal_low_two imm20 rd) Hdecode_source Hsource Hdecode_sail); try assumption.
  intros initial Hrelated Hnext Hmisa Heven.
  exact (scalar_sail_jal_run_matching_target board mem h_read initial s imm20 rd Hrelated
    Hnext Hmisa Heven Hsafe).
Qed.
