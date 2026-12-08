(** * Generated scalar read effects in boot ROM *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessReadRam SailByteAssembly.

Open Scope Z_scope.

Lemma scalar_boot_rom_read_effect cfg s mem pa bytes :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_rom_base cfg) (vb_rom_size cfg) pa bytes = true ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = false ->
  sail_scalar_physical_effects cfg _ (SI.MemRead (scalar_ram_read_request pa bytes)) (s, mem) =
    Some (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_boot_rom mem) pa bytes)), Z_to_bv _ 0), (s, mem)).
Proof.
  intros Hbytes Hrom Hram.
  pose proof (ScalarAccessReadRam.scalar_ram_read_request_address pa bytes) as Haddr.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: lazymatch goal with
    | |- _ _ _ (SI.MemRead (scalar_ram_read_request _ ?n)) _ = ?rhs =>
      let req := constr:(scalar_ram_read_request pa n) in
      let count := eval cbv in (sail_nonstandard_scalar_read_bytes req) in
      tryif constr_eq count (Some n)
      then (
        assert (Hcount : sail_nonstandard_scalar_read_bytes req = Some n) by reflexivity;
        cbn [sail_scalar_physical_effects]; rewrite Hcount;
        unfold sail_physical_read_bytes; now rewrite Haddr, Hram, Hrom)
      else (
        let w := eval cbv in (match n with 1%nat => W1 | 2%nat => W2 | 4%nat => W4 | _ => W8 end) in
        change (sail_physical_effects cfg _ (SI.MemRead req) (s, mem) = rhs);
        pose proof (sail_physical_load_replies cfg s mem req w RData false eq_refl eq_refl) as Hreply;
        rewrite Hreply; unfold sail_physical_read, sail_physical_ram, sail_physical_rom;
        rewrite Haddr;
        change (range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa w = false) in Hram;
        change (range_contains (vb_rom_base cfg) (vb_rom_size cfg) pa w = true) in Hrom;
        now rewrite Hram, Hrom)

    end.
Qed.

Theorem sail_read_scalar_boot_rom_from_bytes cfg s mem pa bytes :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_rom_base cfg) (vb_rom_size cfg) pa bytes = true ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = false ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr pa) (Z.of_nat bytes) false)
    (s, mem) (scalar_ram_read_payload (sail_boot_rom mem) pa bytes, tt) (s, mem) trace.
Proof.
  intros Hbytes Hrom Hram.
  pose proof (sail_from_bytes_le_scalar_count bytes Hbytes) as Hroundtrip.
  pose proof (scalar_boot_rom_read_effect cfg s mem pa bytes Hbytes Hrom Hram) as Hhandle.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: unfold Sail.read_ram, Sail.__id; eexists; econstructor; [exact Hhandle |].
  all: cbn beta iota zeta; unfold scalar_ram_read_payload; rewrite Hroundtrip; constructor.
Qed.
