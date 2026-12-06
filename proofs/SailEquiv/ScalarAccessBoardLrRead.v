(** * LR memory reads through the scalar board bus *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords ConcurrencyInterfaceTypesV2.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus RamWriteAdapter LrScEquiv ScalarAccessBoardRamRoute
  ScalarAccessBoardBoundary RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_board_lr_width aq rl pa w :
  sail_physical_width (sail_lr_read_request aq rl pa w) = Some w.
Proof.
  destruct w; cbn [sail_physical_width sail_lr_read_request
    width_bytes_Z width_bytes bus_width]; reflexivity.
Qed.

Local Lemma scalar_board_lr_kind aq rl pa w :
  sail_physical_read_kind (sail_lr_read_request aq rl pa w) = Some (RData, true).
Proof.
  unfold sail_physical_read_kind, sail_lr_read_request, sail_lr_read_kind_value,
    sail_lr_access.
  destruct aq, rl; reflexivity.
Qed.

(** The generated reserved-read event has the same RAM result under the
    physical board handler as under the dedicated LR envelope. This is the
    handler bridge needed before composing LR with the ordinary scalar fetch
    and translation prefixes. *)
Theorem scalar_sail_board_lr_mem_read_ram `{FloatOps}
    bcfg s mem aq rl pa w :
  lrsc_width_supported_b w = true ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa w = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (ST.Defs.sail_mem_read (lr_mem_read_request aq rl pa w))
    (s, mem)
    (Values.Ok
      (ST.Defs.bytes_of_bv
        (Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes (sail_main_ram mem) pa
          (width_bytes w)))),
       ST.Defs.bools_of_bv (Z_to_bv _ 0)))
    (s, mem) tr.
Proof.
  intros Hsupported Hrange.
  pose proof (scalar_board_lr_width aq rl pa w) as Hwidth.
  pose proof (scalar_board_lr_kind aq rl pa w) as Hkind.
  assert (Hnonstandard : sail_nonstandard_scalar_read_bytes
      (sail_lr_read_request aq rl pa w) = None).
  { unfold sail_nonstandard_scalar_read_bytes, sail_lr_read_request,
      sail_lr_access, sail_lr_read_kind_value.
    destruct aq, rl; reflexivity. }
  assert (Haddress : ram_address (sail_lr_read_request aq rl pa w) = pa).
  { unfold ram_address, sail_lr_read_request, sail_lr_access,
      sail_lr_read_kind_value.
    destruct aq, rl; apply Z_to_bv_bv_unsigned. }
  assert (Hhandler : sail_scalar_physical_effects bcfg _
      (SI.MemRead (sail_lr_read_request aq rl pa w)) (s, mem) =
      Some (inl (Z_to_bv _ (little_endian_to_bv 8
        (mem_read_bytes (sail_main_ram mem) pa (width_bytes w))), Z_to_bv _ 0), (s, mem))).
  { cbn [sail_scalar_physical_effects].
    rewrite Hnonstandard.
    rewrite (sail_physical_load_ram bcfg s mem (sail_lr_read_request aq rl pa w) w
      RData true Hwidth Hkind).
    - now rewrite Haddress.
    - now rewrite Haddress. }
  exists [SI.IEvent (SI.MemRead (sail_lr_read_request aq rl pa w))
    (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_main_ram mem) pa (width_bytes w))), Z_to_bv _ 0))].
  unfold ST.Defs.sail_mem_read. cbn beta iota zeta.
  econstructor; [exact Hhandler |]. cbn beta iota zeta. constructor.
Qed.

(** The matching source-side LR transaction is an ordinary RData RAM load.
    Thus a prefix already routed for instruction fetch/page walks composes
    with the exact request and response emitted by the generated LR. *)
Theorem scalar_sail_board_lr_route_append ram_size sys h s prefix pa w data :
  R_scalar_board_boundary sys h s ->
  Forall (scalar_board_ram_txn (sail_rva20s64_board_config ram_size)) prefix ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    prefix sys sys ->
  range_contains 0x80000000 ram_size pa w = true ->
  bus_txns_step
    (ram_bus_step 0x80000000 ram_size)
    [(BusLoad pa w RData, BusOk data)] (sys_ram sys) (sys_ram sys) ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (prefix ++ [(BusLoad pa w RData, BusOk data)]) sys sys.
Proof.
  intros Hboundary Hprefix Hroute Hrange Hread.
  destruct Hboundary as [Hsingle_boundary Hhart0 Hbuffer Hrelated Hdevices Hcache Hcontrols Hsoftware].
  assert (Hroute_lr : bus_txns_step
      (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
      [(BusLoad pa w RData, BusOk data)] sys sys).
  { assert (Hone : Forall
        (scalar_board_ram_txn (sail_rva20s64_board_config ram_size))
        [(BusLoad pa w RData, BusOk data)]).
    { constructor; [split; [exact I | exact Hrange] | constructor]. }
    pose proof (@scalar_sail_board_ram_txns_route_from_state ram_size
      [(BusLoad pa w RData, BusOk data)] sys (sys_ram sys) (sys_ram sys)
      Hsingle_boundary eq_refl
      Hone Hread) as Hroute_single.
    assert (Heta : BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) = sys).
    { destruct sys. reflexivity. }
    now rewrite Heta in Hroute_single. }
  eapply bus_txns_step_append; eassumption.
Qed.
