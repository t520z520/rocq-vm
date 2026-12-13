(** * Typed RAM writes and address announcements for scalar chunk sizes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessWritePacking.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_ram_write_request (pa : paddr) (bytes : nat) : SI.MemReq.t :=
  SI.MemReq.make (ST.AK_Write (ST.Write_plain, ST.Store ST.Data)) pa tt (N.of_nat bytes) 0%N.

Local Lemma scalar_ram_write_request_address pa bytes :
  ram_address (scalar_ram_write_request pa bytes) = pa.
Proof.
  unfold ram_address, scalar_ram_write_request. cbn [SI.MemReq.address].
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma scalar_ram_write_effect cfg s mem pa bytes value tags :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = true ->
  sail_scalar_physical_effects cfg _ (SI.MemWrite (scalar_ram_write_request pa bytes) value tags) (s, mem) =
    Some (inl None, (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) pa
        (bv_to_little_endian (Z.of_nat bytes) 8 (bv_unsigned value))))).
Proof.
  intros Hbytes Hrange.
  pose proof (scalar_ram_write_request_address pa bytes) as Haddr.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: try solve [
    erewrite sail_nonstandard_scalar_store_ram by (first [reflexivity | now rewrite Haddr]);
    now rewrite Haddr].
  all: lazymatch goal with
  | |- _ _ _ (SI.MemWrite (scalar_ram_write_request _ ?n) _ _) _ = ?rhs =>
    let w := eval cbv in (match n with 1%nat => W1 | 2%nat => W2 | 4%nat => W4 | _ => W8 end) in
    change (range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa w = true) in Hrange;
    change ((if sail_physical_ram cfg (ram_address (scalar_ram_write_request pa n)) w then
      Some (inl None, (s, mkSailPhysicalMemory (sail_boot_rom mem)
        (apply_ram_write (sail_main_ram mem)
          (ram_address (scalar_ram_write_request pa n), w, Z_to_bv 64 (bv_unsigned value)))))
      else Some (inr tt, (s, mem))) = rhs)
  end.
  all: rewrite Haddr; unfold sail_physical_ram; rewrite Hrange.
  all: unfold apply_ram_write, word_to_le_bytes;
    rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
  all: pose proof (bv_unsigned_in_range _ value) as [Hvalue Hbound]; split; [exact Hvalue|].
  all: eapply Z.lt_le_trans; [exact Hbound | vm_compute; congruence].
Qed.

Theorem sail_write_scalar_ram_bytes cfg s mem pa bytes (data : mword (8 * Z.of_nat bytes)) :
  (1 <= bytes <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa bytes = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram ST.Write_plain (ST.Store ST.Data) (ST.Physaddr pa) (Z.of_nat bytes) data tt)
    (s, mem) true (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) pa
        (bv_to_little_endian (Z.of_nat bytes) 8 (bv_unsigned data)))) trace.
Proof.
  intros Hbytes Hrange.
  pose proof (sail_to_bytes_le_scalar_count bytes data Hbytes) as Hdata.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: unfold Sail.write_ram, Sail.__id; eexists;
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM];
    lazymatch type of Hbytes with
    | (1 <= ?n <= 8)%nat =>
      lazymatch goal with
      | |- sail_run _ _ _ _ ?state _ =>
        eapply SailRunNext with (v := inl None) (s1 := state);
          [rewrite ?autocast_refl, ?cast_N_refl, <- Hdata;
           apply (scalar_ram_write_effect cfg s mem pa n); assumption | constructor]
      end
    end.
Qed.

Theorem sail_announce_scalar_ram_write cfg s mem pa bytes :
  (1 <= bytes <= 8)%nat ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) (ST.Physaddr pa) (Z.of_nat bytes))
    (s, mem) tt (s, mem)
    [SI.IEvent (SI.MemAddressAnnounce (scalar_ram_write_request pa bytes)) tt].
Proof.
  intro Hbytes.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  all: unfold Sail.write_ram_ea;
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM];
    econstructor; [rewrite ?autocast_refl, ?cast_N_refl; reflexivity | constructor].
Qed.
