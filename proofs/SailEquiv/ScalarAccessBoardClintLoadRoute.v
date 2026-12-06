(** * Concrete source board route for a CLINT mtime load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace ClintEquiv_Profile
  ClintEquiv_TimerW8 ClintEquiv_Inputs.

Import ListNotations.
Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.

(** The generated Sail-profile board routes the source mtime read through its
    CLINT device and leaves the board state unchanged. *)
Theorem scalar_sail_board_mtime_load_route ram_size sys s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)
    (BusLoad board_mtime_pa W8 RData) sys
    (BusOk (clint_mtime (sys_clint sys))) sys.
Proof.
  intros Hhart Hclint.
  replace sys with
    (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
    at 3 by (destruct sys; reflexivity).
  eapply Route_CLINT.
  - unfold req_in_range, board_mtime_pa, sail_rva20s64_board_config.
    vm_compute. reflexivity.
  - unfold sail_rva20s64_board_config.
    cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
    change (sail_clint_transaction 0x02000000 0xC0000
      (BusLoad board_mtime_pa W8 RData) (sys_clint sys) =
      (BusOk (clint_mtime (sys_clint sys)), sys_clint sys)).
    destruct (sail_clint_mtime_w8_load_agrees reject_effects (sys_clint sys) s Hhart Hclint)
      as [? [_ Htransaction]].
    exact Htransaction.
Qed.

(** Board MMIO observation keeps the matching device transaction exactly. *)
Theorem scalar_sail_board_mtime_load_observation ram_size sys :
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    [(BusLoad board_mtime_pa W8 RData,
      BusOk (clint_mtime (sys_clint sys)))] =
    [(BusLoad board_mtime_pa W8 RData,
      BusOk (clint_mtime (sys_clint sys)))].
Proof.
  unfold board_mmio_trace. cbn [flat_map board_mmio_transaction].
  unfold board_device_request, req_in_sail_sig_range, req_in_range, board_mtime_pa,
    sail_rva20s64_board_config.
  cbv [vb_clint_base vb_clint_size vb_sail_profile width_bytes_Z width_bytes].
  vm_compute. reflexivity.
Qed.
