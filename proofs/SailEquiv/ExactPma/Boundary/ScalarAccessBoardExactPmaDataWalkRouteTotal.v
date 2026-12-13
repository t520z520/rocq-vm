(** * Any exact-board data translation has a RAM-routed walk trace *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge BoardMmioTrace
  ScalarAccessSourceTranslationTotal ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_data_walk_route_total cs priv tlb va access sys :
  scalar_source_single_hart sys ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv access va walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      walk (sys_ram sys) (sys_ram sys) /\
    Forall scalar_ram_load_store_success walk /\
    bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys /\
    board_mmio_trace board walk = [].
Proof.
  intro Hsingle.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    access va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Htranslation & Hram & Hsuccess).
  pose proof (scalar_successful_ram_transactions_routable board walk (sys_ram sys) (sys_ram sys)
    Hsuccess Hram) as Hrequests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk sys (sys_ram sys)
    Hsingle Hrequests Hram) as Hbus.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hbus
    by (destruct sys; reflexivity).
  exists walk, result.
  split; [exact Htranslation|]. split; [exact Hram|].
  split; [exact Hsuccess|]. split; [exact Hbus|].
  apply sail_board_ram_traffic_projects_empty.
  eapply Forall_impl; [|exact Hrequests].
  intros txn Hrequest. exact (proj1 Hrequest).
Qed.

Corollary scalar_exact_board_data_walk_route cs priv tlb va access sys walk result :
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb priv access va walk result ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  Forall scalar_ram_load_store_success walk /\
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys /\
  board_mmio_trace board walk = [].
Proof.
  intros Hsingle Htranslation Hram.
  destruct (scalar_exact_board_data_walk_route_total cs priv tlb va access sys Hsingle)
    as (canonical & canonical_result & Hcandidate & Hcandidate_ram & Hsuccess & Hbus & Hmmio).
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv access va
    walk result canonical canonical_result Htranslation Hcandidate Hram Hcandidate_ram)
    as [Hwalk _].
  subst canonical. exact (conj Hsuccess (conj Hbus Hmmio)).
Qed.
