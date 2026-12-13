(** * Interface between matched fetch and board instruction dispatch *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Sv39 Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler ScalarAccessSourceRamTrace.

Open Scope Z_scope.

(** The match identifies the fetched raw bits, or the exact exception
    context. Decoding the generated instruction is a subsequent step. *)
Inductive scalar_board_fetch_agrees :
    TlbState -> FetchResult -> ST.FetchResult -> Prop :=
| ScalarBoardFetchCompressed lo tlb ic :
    scalar_board_fetch_agrees tlb
      (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb ic) (ST.F_RVC lo)
| ScalarBoardFetchBase raw tlb ic :
    scalar_board_fetch_agrees tlb (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw)
| ScalarBoardFetchError exc va tlb trap :
    scalar_address_exception exc trap ->
    scalar_board_fetch_agrees tlb (FetchFault exc va tlb)
      (ST.F_Error (scalar_address_exception_context trap va)).

Definition scalar_board_fetch_replay sys h txns source result final_tlb : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  Forall scalar_ram_load_store_success txns /\
  scalar_board_fetch_agrees final_tlb source result /\
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct (board_to_platform_cfg board 0) h txns source /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns (sys_ram sys) (sys_ram sys) /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) result
        (fetched, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
      R_hart (set_tlb h final_tlb) fetched /\
      R_scalar_direct_translation_cache final_tlb fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled).

Lemma scalar_board_fetch_replay_base_run sys h txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct (board_to_platform_cfg board 0) h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns (sys_ram sys) (sys_ram sys) /\
    exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled).
Proof.
  intros board mem [_ [_ Hfetch]] sampled Hhart Hcache Hcontrols.
  destruct (Hfetch sampled Hhart Hcache Hcontrols)
    as (Hsource & Hbus & fetched & tr & Hsail & _ & Htlb & Hframe).
  split; [exact Hsource|]. split; [exact Hbus|].
  exists fetched, tr. exact (conj Hsail (conj Htlb Hframe)).
Qed.
