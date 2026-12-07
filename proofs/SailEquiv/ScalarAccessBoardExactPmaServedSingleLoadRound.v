(** * Replay a sampled misaligned RAM LOAD from its served source result *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  ScalarAccessPointerMask RamChunks ScalarAccessMisalignedRam ScalarAccessReadRangeSource
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaSingleFragmentRamLoadRound ScalarAccessBoardExactPmaServedSingleLoad.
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

Definition scalar_exact_board_served_single_load_admissible i s mem : Prop :=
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
      exists data_bus bytes final_tlb,
        load_scalar_using translate_addr_direct cfg cs (hart_priv h) [] tlb va w data_bus
          (LoadOk bytes final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Lemma scalar_exact_board_served_single_load_is_single_fragment i s mem :
  scalar_exact_board_served_single_load_admissible i s mem ->
  scalar_exact_board_single_fragment_ram_load_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs va eff.
  pose proof Hrelated as (_ & _ & Hboundary).
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpmm & Hmisalign & Hsingle & data_bus & bytes & final_tlb & Hload & Hdata).
  split; [exact Hpmm|]. split; [exact Hmisalign|]. split; [exact Hsingle|].
  destruct (scalar_exact_board_served_single_load_policy sys h s tlb va w data_bus bytes
    final_tlb Hboundary Hmisalign Hsingle Hload Hdata)
    as (pa & walk & reads & _ & Htranslate & Hwalk & Hperm & Hrange).
  exists pa, final_tlb, walk. exact (conj Htranslate (conj Hwalk (conj Hperm Hrange))).
Qed.

Lemma scalar_exact_board_single_fragment_ram_load_is_served i s mem :
  scalar_exact_board_single_fragment_ram_load_admissible initial_ram disk sectors i s mem ->
  scalar_exact_board_served_single_load_admissible i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hpolicy).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs va eff.
  pose proof Hrelated as (_ & _ & Hboundary).
  destruct (Hpolicy sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpmm & Hmisalign & Hsingle & pa & final_tlb & walk & Htranslate & Hwalk & Hperm & Hrange).
  split; [exact Hpmm|]. split; [exact Hmisalign|]. split; [exact Hsingle|].
  change (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa
    (width_bytes w) = true) in Hrange.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbn [width_bytes]; lia).
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa (width_bytes w)
    false Hsize Hlen Hrange Htable) as (Hpma & _ & Hwrap & _).
  unfold sail_physical_byte_range in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  destruct (scalar_ram_read_range_success (vb_ram_base board) (vb_ram_size board)
    translate_addr_direct cfg cs (hart_priv h) tlb (sys_ram sys)
    va pa (width_bytes w) final_tlb pma_ram_attrs walk
    Htranslate Hpma eq_refl Hperm Hlo Hhi Hwrap) as (reads & Hread & _ & Hreads).
  exists (walk ++ reads), (mem_read_bytes (sys_ram sys) pa (width_bytes w)), final_tlb.
  split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs (hart_priv h)
      [] tlb va w _ _ eq_refl Hmisalign)).
    change (scalar_read_ranges translate_addr_direct cfg cs (hart_priv h) [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadOk (mem_read_bytes (sys_ram sys) pa (width_bytes w)) final_tlb)).
    change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])
      in Hsingle.
    now rewrite Hsingle.
  - eapply bus_txns_step_append; eassumption.
Qed.

Theorem scalar_exact_board_served_single_load_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_single_load_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_single_fragment_ram_load_round initial_ram disk sectors i sys h s Hrelated).
  now apply scalar_exact_board_served_single_load_is_single_fragment.
Qed.

End Replay.
