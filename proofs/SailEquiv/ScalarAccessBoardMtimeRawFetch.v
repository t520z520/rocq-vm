(** * Sampled fetch preparation for fixed Bare CLINT W8 LOADs *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart Decode Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  MemComposition ScalarAccessLoadRawDecode ScalarAccessBoardFetchReplay
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  FenceEquiv SailPhysicalBus SailScalarPhysicalBus ClockBridge PrivEquiv_MretSretMacro
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessBoardBoundary
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

(** A raw decoded W8 LOAD at a matched fixed-board fetch supplies the exact
    source and generated fetch witnesses consumed by the CLINT mtime macro.
    The sampled state premises are explicit: callers usually obtain them
    from the board's MIP sampling/update boundary. *)
Theorem scalar_board_mtime_raw_fetch_witness sys h txns raw tlb ic
    rs rd delta :
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load W8 true rd rs delta) ->
  scalar_board_fetch_replay sys h txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    exists imm : bv 12,
      delta = sext64 imm /\
      fetch_instr_direct cfg h txns
        (FetchOk 4 raw (Some (I_Load W8 true rd rs (sext64 imm))) tlb ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns
        (sys_ram sys) (sys_ram sys) /\
      exists fetched trace,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          (ST.F_Base (encode_load W8 true imm rs rd))
          (fetched, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
        R_scalar_direct_translation_cache tlb fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled).
Proof.
  intros Hop Hdecode Hreplay sampled Hhart Hcache Hcontrols.
  destruct (scalar_load_raw_decode raw W8 true rd rs delta Hop Hdecode)
    as (imm & Hraw & Hdelta & _).
  destruct (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay
    sampled Hhart Hcache Hcontrols) as (Hsource & Hbus & Hsail).
  rewrite Hdecode in Hsource.
  rewrite Hdelta in Hsource.
  destruct Hsail as (fetched & trace & Hrun & Htlb & Hframe).
  rewrite Hraw in Hrun.
  exists imm. split; [exact Hdelta|]. split.
  - exact Hsource.
  - split; [exact Hbus|]. exists fetched, trace.
    split; [exact Hrun|]. split; [exact Htlb|exact Hframe].
Qed.

(** Prepare the shared sampled fetch, RAM route, and counter guards for a
    raw W8 LOAD before the device-specific address and PMP checks. *)
Theorem scalar_board_raw_clint_w8_fetch sys h s txns raw rd rs delta tlb ic :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  R_scalar_board_reachable_profile sys h s ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load W8 true rd rs delta) ->
  scalar_board_fetch_replay sys h txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists imm : bv 12,
    delta = sext64 imm /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true /\
    fetch_instr_direct cfg h txns
      (FetchOk 4 raw (Some (I_Load W8 true rd rs (sext64 imm))) tlb ic) /\
    Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) txns /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    (exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Base (encode_load W8 true imm rs rd)) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) /\
    Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0") /\
    Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0").
Proof.
  intros mem s_irq sampled [[Hboundary Hzero] Hmisa] Hop Hdecode Hreplay.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys 0 false h s mem
    (scalar_boundary_hart_related _ _ _ Hboundary) HS
    (scalar_boundary_devices_related _ _ _ Hboundary) (scalar_boundary_software_mip _ _ _ Hboundary))
    as (t_irq & _ & Hirq_rel & _ & _).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s);
      [|exact (scalar_boundary_direct_cache _ _ _ Hboundary)].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  pose proof (scalar_board_sv39_controls_frame s sampled (scalar_board_controls_through_irq_sample s)
    (scalar_boundary_controls _ _ _ Hboundary)) as Hsample_controls.
  destruct (scalar_board_mtime_raw_fetch_witness sys h txns raw tlb ic rs rd delta Hop Hdecode Hreplay
    sampled Hsample Hsample_cache Hsample_controls) as (imm & Hdelta & Hsource & Hbus & Hmatch).
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { eapply scalar_successful_ram_transactions_routable; [exact (proj1 Hreplay)|exact Hbus]. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) txns).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 txns sys (sys_ram sys)
    (scalar_boundary_single_hart _ _ _ Hboundary) Hrequests Hbus) as Hroute.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute by (destruct sys; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  pose proof (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as Hcounters.
  exists imm. exact (conj Hdelta (conj HS (conj Hsource (conj Hrange (conj Hroute (conj Hmatch Hcounters)))))).
Qed.
