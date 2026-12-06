(** * Concrete board effects for successful aligned SC RAM writes *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords ConcurrencyInterfaceTypesV2.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun LrScEquiv
  RamWriteAdapter SailPhysicalBus SailScalarPhysicalBus ScalarAccessWritePacking.

Open Scope Z_scope.

Lemma sail_board_sc_request_width aq rl pa w :
  sail_physical_width (LrScEquiv.sail_sc_write_request aq rl pa w) = Some w.
Proof.
  destruct w; reflexivity.
Qed.

Lemma sail_board_sc_request_address aq rl pa w :
  ram_address (LrScEquiv.sail_sc_write_request aq rl pa w) = pa.
Proof.
  unfold ram_address, LrScEquiv.sail_sc_write_request.
  cbn [SI.MemReq.address]. apply Z_to_bv_bv_unsigned.
Qed.

Lemma sail_board_sc_request_kind aq rl pa w :
  sail_physical_write_kind (LrScEquiv.sail_sc_write_request aq rl pa w) =
    Some (Some true).
Proof.
  unfold sail_physical_write_kind.
  rewrite LrScEquiv.sail_sc_write_request_access.
  destruct aq, rl; reflexivity.
Qed.

Lemma sail_board_sc_request_not_plain aq rl pa w :
  sail_nonstandard_scalar_write_bytes (LrScEquiv.sail_sc_write_request aq rl pa w) = None.
Proof.
  unfold sail_nonstandard_scalar_write_bytes.
  rewrite LrScEquiv.sail_sc_write_request_access.
  destruct aq, rl; reflexivity.
Qed.

(** Actual board handler result for the successful conditional write event.
    Unlike a plain store, SC carries its conditional-success status and uses
    the generated aq/rl-tagged request. *)
Lemma sail_board_sc_ram_write_effect cfg s mem aq rl pa w value tags :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa w = true ->
  sail_scalar_physical_effects cfg _
    (SI.MemWrite (LrScEquiv.sail_sc_write_request aq rl pa w) value tags) (s, mem) =
  Some (inl (Some true),
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, w, Z_to_bv 64 (bv_unsigned value))))).
Proof.
  intro Hrange.
  pose proof (sail_board_sc_request_width aq rl pa w) as Hwidth.
  pose proof (sail_board_sc_request_address aq rl pa w) as Haddr.
  pose proof (sail_board_sc_request_kind aq rl pa w) as Hkind.
  pose proof (sail_board_sc_request_not_plain aq rl pa w) as Hstandard.
  cbn [sail_scalar_physical_effects]. rewrite Hstandard.
  cbn [sail_physical_effects with_registers_and_bus].
  rewrite Hwidth, Hkind. unfold sail_physical_ram. rewrite Haddr. now rewrite Hrange.
Qed.

(** The generated SC announce request is acknowledged at the same board
    boundary while leaving all RAM and device state unchanged. *)
Lemma sail_board_sc_ram_announce_effect cfg s mem aq rl pa w :
  sail_scalar_physical_effects cfg _
    (SI.MemAddressAnnounce (LrScEquiv.sail_sc_write_request aq rl pa w)) (s, mem) =
  Some (tt, (s, mem)).
Proof.
  pose proof (sail_board_sc_request_width aq rl pa w) as Hwidth.
  pose proof (sail_board_sc_request_kind aq rl pa w) as Hkind.
  pose proof (sail_board_sc_request_not_plain aq rl pa w) as Hstandard.
  cbn [sail_scalar_physical_effects]. rewrite Hstandard.
  cbn [sail_physical_effects with_registers_and_bus]. now rewrite Hwidth, Hkind.
Qed.

(** Actual generated one-chunk SC address announcement. This is the event
    issued by [write_ram_ea] before checked data writes. *)
Lemma sail_board_sc_announce_w8 cfg s mem aq rl pa :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram_ea (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 8)
    (s, mem) tt (s, mem)
    [SI.IEvent (SI.MemAddressAnnounce (LrScEquiv.sail_sc_write_request aq rl pa W8)) tt].
Proof.
  pose proof (sail_board_sc_ram_announce_effect cfg s mem aq rl pa W8) as Hannounce.
  destruct aq, rl.
  all: unfold Sail.write_ram_ea.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with (v := tt) (s1 := (s, mem)).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hannounce).
  all: try apply SailRunRet.
Qed.

(** Actual generated [write_ram] event for an aligned W8 SC. The event
    response is conditional success, and the board RAM is updated with the
    value reconstructed from the generated little-endian byte vector. *)
Lemma sail_board_sc_write_ram_w8 cfg s mem aq rl pa (data : word64) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W8 = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 8 data tt)
    (s, mem) true
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W8,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data)))))) trace.
Proof.
  intro Hrange.
  pose proof (sail_board_sc_ram_write_effect cfg s mem aq rl pa W8
    (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data)) (Z_to_bv 0 0) Hrange) as Hwrite_event.
  pose proof (sail_to_bytes_le_scalar_count 8 data ltac:(lia)) as Hbytes.
  destruct aq, rl.
  all: eexists.
  all: unfold Sail.write_ram, Sail.__id.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with
    (v := inl (Some true))
    (s1 := (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W8,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data))))))).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hwrite_event).
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
    Sail.__WriteRAM_Meta].
  all: constructor.
Qed.
