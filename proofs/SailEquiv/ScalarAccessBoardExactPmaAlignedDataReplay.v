(** * Classify and replay aligned scalar data accesses after actual sampled fetch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessSourceRamTrace
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardSourceAlignedLoadTotal ScalarAccessBoardSourceAlignedStoreTotal
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaDispatchLoadProtection ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaDispatchTranslationTrap
  ScalarAccessBoardExactPmaDispatchRamLoad ScalarAccessBoardExactPmaDispatchRamStore.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** A translation or protection denial needs no further data-route
    premise. For an allowed access, require RAM and, on writes, disjoint
    cached instruction bytes. *)
Definition scalar_exact_board_aligned_data_route h s tlb (ic : ICacheState) acc va w : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv acc in
  (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
  is_aligned va w = true /\
  forall walk pa tlb' attrs,
    translate_addr_direct cfg cs tlb priv acc va walk (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w acc = true ->
    pma_check_access cfg pa w acc false false = Some attrs ->
    pma_mem_type attrs = MainMemory /\
    (acc = AccStore -> forall addr b, ic !! addr = Some b ->
      bv_unsigned addr < bv_unsigned pa \/
      bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr).

Inductive scalar_exact_board_aligned_data_encoding h s tlb ic raw : Prop :=
| ExactAlignedLoad w signed rd rs delta :
    bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
    decode32 raw = Some (I_Load w signed rd rs delta) ->
    scalar_exact_board_aligned_data_route h s tlb ic AccLoad (bv_add (read_xreg h rs) delta) w ->
    scalar_exact_board_aligned_data_encoding h s tlb ic raw
| ExactAlignedStore w rs1 rs2 delta :
    bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
    decode32 raw = Some (I_Store w rs1 rs2 delta) ->
    scalar_exact_board_aligned_data_route h s tlb ic AccStore (bv_add (read_xreg h rs1) delta) w ->
    scalar_exact_board_aligned_data_encoding h s tlb ic raw.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_aligned_data_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      scalar_exact_board_aligned_data_encoding h s tlb ic raw.

Local Lemma scalar_exact_board_complete_data_round i sys h s sys' h' final trace :
  related sys h s ->
  scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final ->
  sail_macro_step handle (input_step_no i) false (fun _ => true)
    s (board_memory sys) false final (board_memory sys') trace ->
  R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
  icache_byte_matches_ram (sys_ram sys') (hart_icache h') ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & _ & _) [[Hsource _ _] _] Hrun Hnext Hcache.
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [|exact (conj Hcache Hnext)].
  eapply rt_trans; [exact Hreach|].
  now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
Qed.

Theorem scalar_exact_board_aligned_data_round i sys h s :
  related sys h s ->
  scalar_exact_board_aligned_data_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & fetched & t_fetch & Hfetch & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Hpc & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hfetch)
    as (txns & tlb & ic & Hmatch & Htrace & _).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as [w signed rd rs delta Hop Hdecode Hroute | w rs1 rs2 delta Hop Hdecode Hroute];
    destruct Hroute as (Hpmm & Halign & Hroute).
  - set (va := bv_add (read_xreg h rs) delta) in *.
    destruct (scalar_sail_board_source_aligned_load_total 0x80000000 0 (hart_csr h)
      (hart_priv h) tlb va w (sys_ram sys) ltac:(lia) Halign)
      as (walk & [pa tlb'|exc] & Htranslate & Hwalk & _ & Hkind).
    + destruct Hkind as (_ & [[Hdenied _] | [Hpmp (attrs & Hpma & Hio)]]).
      * destruct (scalar_exact_board_reachable_aligned_load_protection_fault initial_ram disk sectors
          sys h s (input_step_no i) txns raw w signed rd rs delta tlb ic pa tlb' walk fetched t_fetch
          Hreach Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hdenied)
          as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
        exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
          Hrelated Hclocked Hrun Hnext Hcache).
      * destruct (Hroute walk pa tlb' attrs Htranslate Hpmp Hpma) as (Hram & _).
        destruct Hio as [(_ & Hrange & _) | Hio]; [|congruence].
        destruct (scalar_exact_board_reachable_aligned_ram_load initial_ram disk sectors
          sys h s (input_step_no i) txns raw w signed rd rs delta tlb ic pa tlb' walk fetched t_fetch
          Hreach Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hpmp Hrange)
          as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
        exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
          Hrelated Hclocked Hrun Hnext Hcache).
    + destruct (scalar_exact_board_dispatch_reachable_aligned_load_translation_fault initial_ram disk sectors
        sys h s (input_step_no i) raw w signed rd rs delta tlb ic txns walk exc fetched t_fetch
        Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Htrace Hmatch Halign Htranslate Hwalk)
        as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
      exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
        Hrelated Hclocked Hrun Hnext Hcache).
  - set (va := bv_add (read_xreg h rs1) delta) in *.
    destruct (scalar_sail_board_source_aligned_store_total 0x80000000 0 (hart_csr h)
      (hart_priv h) tlb va w (read_xreg h rs2) (sys_ram sys) ltac:(lia) Halign)
      as (walk & [pa tlb'|exc] & Htranslate & Hwalk & _ & Hkind).
    + destruct Hkind as (_ & [[Hdenied _] | [Hpmp (attrs & Hpma & Hio)]]).
      * destruct (scalar_exact_board_reachable_aligned_store_protection_fault initial_ram disk sectors
          sys h s (input_step_no i) txns raw w rs1 rs2 delta tlb ic pa tlb' walk fetched t_fetch
          Hreach Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hdenied)
          as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
        exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
          Hrelated Hclocked Hrun Hnext Hcache).
      * destruct (Hroute walk pa tlb' attrs Htranslate Hpmp Hpma) as (Hram & Hdisjoint).
        destruct Hio as [(_ & Hrange & _) | Hio]; [|congruence].
        destruct (scalar_exact_board_reachable_aligned_ram_store initial_ram disk sectors
          sys h s (input_step_no i) txns raw w rs1 rs2 delta tlb ic pa tlb' walk fetched t_fetch
          Hreach Hboundary Hwait Hnone Hop Hdecode Hmatch Hcoherent Hpmm Halign Htranslate Hwalk Hpmp Hrange
          (Hdisjoint eq_refl)) as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
        exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
          Hrelated Hclocked Hrun Hnext Hcache).
    + destruct (scalar_exact_board_dispatch_reachable_aligned_store_translation_fault initial_ram disk sectors
        sys h s (input_step_no i) raw w rs1 rs2 delta tlb ic txns walk exc fetched t_fetch
        Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Htrace Hmatch Halign Htranslate Hwalk)
        as (final & trace & _ & Hrun & _ & Hclocked & Hnext & Hcache).
      exact (scalar_exact_board_complete_data_round i sys h s _ _ final trace
        Hrelated Hclocked Hrun Hnext Hcache).
Qed.

End Replay.
