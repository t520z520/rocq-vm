(** * Replay a sampled misaligned RAM LOAD through one virtual fragment *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule ScalarAccessPointerMask ScalarAccessLoadRawDecode
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessDecodedDataOpcode
  ScalarAccessBoardExactPmaMisalignedRamLoadReplay ScalarAccessBoardExactPmaMisalignedRamLoadRound.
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

Definition scalar_exact_board_single_fragment_ram_load_admissible i s mem : Prop :=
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
      let va := bv_add (read_xreg h rs) delta in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = false /\
      scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
      exists pa final_tlb walk,
        translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa final_tlb) /\
        bus_txns_step bus walk (sys_ram sys) (sys_ram sys) /\
        scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
          (width_bytes w) pma_ram_attrs) = None /\
        range_contains (vb_ram_base board) (vb_ram_size board) pa w = true.

Lemma scalar_exact_board_bare_misaligned_ram_load_admissible_is_single_fragment i s mem :
  scalar_exact_board_bare_misaligned_ram_load_admissible initial_ram disk sectors i s mem ->
  scalar_exact_board_single_fragment_ram_load_admissible i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, t_fetch.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hbus cs va eff.
  destruct (Hpolicy sys h txns tlb ic Hrelated Hmem Hsource Hbus)
    as (Hpmm & Hbare & Hmisaligned & Hallow & Hrange).
  change (translation_active cs eff = false) in Hbare.
  split; [exact Hpmm|]. split; [exact Hmisaligned|].
  split; [now rewrite Hbare|].
  exists va, tlb, []. split; [now apply TransDirect_Bare|].
  split; [constructor|]. exact (conj Hallow Hrange).
Qed.

Theorem scalar_exact_board_single_fragment_ram_load_round i sys h s :
  related sys h s ->
  scalar_exact_board_single_fragment_ram_load_admissible i s (board_memory sys) ->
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
    as (Hpmm_machine & Hmisaligned & Hsingle & pa & final_tlb & walk & Htranslate & Hwalk &
      Hallow & Hrange).
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth_valid).
  subst raw delta.
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccLoad).
  pose proof (Hpmm eff Hpmm_machine) as Hpmm_effective.
  destruct (scalar_exact_board_misaligned_ram_load_from_fetch sys h s (input_step_no i)
    w signed imm rs rd tlb ic pa final_tlb txns walk fetched t_fetch
    Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective Hmisaligned Hsingle Htranslate Hwalk Hallow Hrange)
    as (data_bus & final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact & Hcache_post).
  set (bytes := mem_read_bytes (sys_ram sys) pa (width_bytes w)).
  set (value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
  set (h' := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h final_tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [exact (Hcache_post Hcoherent)|exact Hexact].
Qed.

End Replay.
