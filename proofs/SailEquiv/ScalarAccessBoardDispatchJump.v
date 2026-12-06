(** * Clocked JAL and JALR retirement from the matched board fetch interface *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary ClockBridge PCBridge XRegBridge JumpAlignment DecodeEquiv_Jump JumpComposition
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardJumpLink ScalarAccessBoardJal ScalarAccessBoardJalr ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardReservationProfile.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_jump_from_decode `{FloatOps}
    sys h s step_no txns raw tlb ic source_insn sail_insn rd next_pc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let link := bv_add_Z (hart_pc h) 4 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  decode32 raw = Some source_insn ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  ((exists imm, source_insn = I_JAL rd imm /\ next_pc = bv_add (hart_pc h) imm) \/
   (exists rs1 imm, source_insn = I_JALR rd rs1 imm /\
      next_pc = bv_and (bv_add (read_xreg h rs1) imm) (bv_not (Z_to_bv 64 1)))) ->
  (forall initial,
    R_hart (set_icache (set_tlb h tlb) ic) initial ->
    sail_nextpc initial = link ->
    ST.register_lookup sail_r_misa initial = ST.register_lookup sail_r_misa s ->
    bv_bit (hart_pc h) 0 = false ->
    sail_misa_c_enabled s ->
    exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
      (initial, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (put_sail_nextpc initial next_pc) rd link, mem) trace) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime mem link [Hprofile Hreservation] Hwait Hnone Hsource Hdecode
    Hkind Hexecute Hreplay.
  pose proof (proj1 Hreplay) as Htrace.
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  rewrite Hsource in Hfetch.
  pose proof (scalar_board_reachable_profile_misa sys h s Hprofile) as Hmisa.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile) as
    (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (HC : sail_misa_c_enabled s).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear irq (ST.register_lookup sail_priv_reg irq)
    Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_sail_board_jump_link_macro_frames_from_fetch 0x80000000 sys h s step_no
    raw source_insn sail_insn rd next_pc tlb ic txns (proj1 (proj1 Hprofile)) HS Hwait Hnone
    Hkind Hdecode (fun body Hrelated Hpc Hm Hbit => Hexecute body Hrelated Hpc Hm Hbit HC)
    Hfetch Htrace Hcycle Hretire)
    as (final & trace & _ & _ & _ & Hround & _ & _ & _ & Hcontrols & Hreserve).
  eexists _, _, final.
  refine (conj (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols) _).
  assert (Hkeep : hart_wait (write_xreg (set_icache (set_tlb h tlb) ic) rd link) = hart_wait h /\
    hart_reservation (write_xreg (set_icache (set_tlb h tlb) ic) rd link) = hart_reservation h).
  { unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  split.
  - apply R_wfi_boundary_active.
    exact (eq_trans (proj1 Hkeep) Hwait).
  - unfold R_sail_reservation in *.
    exact (eq_trans Hreserve (eq_trans Hreservation (eq_sym (proj2 Hkeep)))).
Qed.

Theorem scalar_sail_board_dispatch_jal `{FloatOps} sys h s step_no txns raw tlb ic imm20 rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = encode_jal imm20 rd ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone -> Hfetch.
  set (imm := bv_concat 21 imm20 (Z_to_bv 1 0)).
  destruct (jump_decode_agrees_jal imm20 rd) as [Hsource Hdecode].
  refine (scalar_sail_board_dispatch_jump_from_decode sys h s step_no txns
    (encode_jal imm20 rd) tlb ic (I_JAL rd (sext64 imm)) (ST.JAL (imm, ST.Regidx rd))
    rd (jump_target h imm) Hprofile Hwait Hnone Hsource Hdecode _ _ Hfetch).
  - left. exists (sext64 imm). split; reflexivity.
  - intros initial Hrel Hpc Hmisa Hbit HC.
    exact (ScalarAccessBoardJal.scalar_sail_jal_run_matching_target board _
      (set_icache (set_tlb h tlb) ic) initial s imm20 rd Hrel Hpc Hmisa Hbit (or_intror HC)).
Qed.

Theorem scalar_sail_board_dispatch_jalr `{FloatOps} sys h s step_no txns raw tlb ic imm rs1 rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = encode_jalr imm rs1 rd ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone -> Hfetch.
  destruct (jump_decode_agrees_jalr imm rs1 rd) as [Hsource Hdecode].
  refine (scalar_sail_board_dispatch_jump_from_decode sys h s step_no txns
    (encode_jalr imm rs1 rd) tlb ic (I_JALR rd rs1 (sext64 imm)) (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd))
    rd (jalr_target h rs1 imm) Hprofile Hwait Hnone Hsource Hdecode _ _ Hfetch).
  - right. exists rs1, (sext64 imm). split; reflexivity.
  - intros initial Hrel Hpc Hmisa _ HC.
    exact (ScalarAccessBoardJalr.scalar_sail_jalr_run_matching_target board _
      (set_icache (set_tlb h tlb) ic) initial s imm rs1 rd Hrel Hpc Hmisa (or_intror HC)).
Qed.
