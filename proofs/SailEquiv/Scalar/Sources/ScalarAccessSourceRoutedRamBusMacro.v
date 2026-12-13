(** Reflect a served source instruction and its store-buffer drain into a
    direct RAM macro, retaining the actual outcome and transaction order. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.
Import ListNotations.
Open Scope Z_scope.

Section RoutedRamBusMacro.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_source_routed_ram_bus_macro sys h body middle final txns :
  hart_sbuf h = [] ->
  board_hart_step board 0%nat sys h (HBus txns) body ->
  bus_txns_step ram_bus txns (sys_ram sys) (sys_ram middle) ->
  bus_txns_step ram_bus (map drain_txn (hart_sbuf body))
    (sys_ram middle) (sys_ram final) ->
  exists outcome,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys)
      (mkHartMacroObservation outcome (txns ++ map drain_txn (hart_sbuf body)))
      (set_sbuf body []) (sys_ram final).
Proof.
  intros Hempty Hstep Hbody Hdrain.
  change (hart_step_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HBus txns) body) in Hstep.
  destruct (hart_step_outcome_add translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HBus txns) body Hstep) as (outcome & Hlabeled).
  exists outcome.
  exact (LabeledMacro translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) outcome (HBus txns)
    body (sys_ram middle) (sys_ram final) Hempty
    (LabeledBoundaryBus translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h outcome txns body Hlabeled)
    Hbody Hdrain).
Qed.

End RoutedRamBusMacro.
