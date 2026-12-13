(** * Actual sampled paging round for a misaligned singleton PMP-denied LOAD *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule MemComposition ScalarAccessPointerMask ScalarAccessLoadRawDecode
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessDecodedDataOpcode
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_single_fragment_load_pmp_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w signed rd rs delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Load w signed rd rs delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := bv_add (read_xreg h rs) delta in
      is_aligned va w = false /\
      scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
      translation_active cs eff = true /\
      exists pa fault tlb_data walk,
        translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault /\
        bus_txns_step bus walk (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_single_fragment_load_pmp_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_single_fragment_load_pmp_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hmisaligned & Hsingle & Hpaged & pa & fault & tlb_data & walk & Htranslation & Hrange & Hdenied & Hwalk).
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth_valid).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  assert (Hlen : Z.to_nat (width_bytes_Z w) = width_bytes w) by apply Nat2Z.id.
  rewrite <- Hlen in Hrange, Hdenied.
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_exact_board_paged_load_pmp_fault_from_fetch sys h s (input_step_no i)
    w signed imm rs rd tlb ic pa fault tlb_data (width_bytes_Z w) txns walk
    fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective (or_intror (conj eq_refl (conj Hmisaligned Hsingle)))
    Hpaged Htranslation Hrange Hdenied Hwalk Hepc Hsd (fun _ => Hnonguest)
    (Hvec (exception_code ExcLoadAccessFault)))
    as (reads & prefix_len & final & trace & _ & _ & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (target := scalar_fault_address va pa fault).
  set (h' := apply_trap (set_icache (set_tlb h tlb_data) ic) false (exception_code ExcLoadAccessFault) target).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h (sys_ram sys) txns 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hcache.
Qed.

End Replay.
