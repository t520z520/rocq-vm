(** * Nonstandard byte-count scalar requests in the Sail physical bus adapter *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter SailPhysicalBus.

Open Scope Z_scope.

Definition sail_nonstandard_scalar_bytes (n : N) : option nat :=
  match n with
  | 3%N => Some 3%nat
  | 5%N => Some 5%nat
  | 6%N => Some 6%nat
  | 7%N => Some 7%nat
  | _ => None
  end.

Definition sail_nonstandard_scalar_read_bytes (req : SI.MemReq.t) : option nat :=
  match SI.MemReq.access_kind req with
  | ST.AK_Read (ST.Read_plain, ST.Load ST.Data) =>
      if N.eqb (SI.MemReq.num_tag req) 0
      then sail_nonstandard_scalar_bytes (SI.MemReq.size req) else None
  | _ => None
  end.

Definition sail_nonstandard_scalar_write_bytes (req : SI.MemReq.t) : option nat :=
  match SI.MemReq.access_kind req with
  | ST.AK_Write (ST.Write_plain, ST.Store ST.Data) =>
      if N.eqb (SI.MemReq.num_tag req) 0
      then sail_nonstandard_scalar_bytes (SI.MemReq.size req) else None
  | _ => None
  end.

Definition sail_physical_byte_range (base size : Z) (pa : paddr) (n : nat) : bool :=
  bool_decide (base <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat n <= base + size).

Definition sail_physical_read_bytes (cfg : VirtBoardConfig) (mem : SailPhysicalMemory)
    (pa : paddr) (n : nat) (ram_only : bool) : option (list byte) :=
  if sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa n then
    Some (mem_read_bytes (sail_main_ram mem) pa n)
  else if negb ram_only && sail_physical_byte_range
      (vb_rom_base cfg) (vb_rom_size cfg) pa n then
    Some (mem_read_bytes (sail_boot_rom mem) pa n)
  else None.

Definition sail_scalar_physical_effects (cfg : VirtBoardConfig) :
    effect_handler_on (ST.regstate * SailPhysicalMemory) :=
  fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * SailPhysicalMemory)) with
    | SI.MemRead req => fun '((s, mem) as state) =>
        match sail_nonstandard_scalar_read_bytes req with
        | Some n =>
            match sail_physical_read_bytes cfg mem (ram_address req) n false with
            | Some bytes => Some (inl (Z_to_bv _ (little_endian_to_bv 8 bytes), Z_to_bv _ 0), state)
            | None => Some (inr tt, state)
            end
        | None => sail_physical_effects cfg _ (SI.MemRead req) state
        end
    | SI.MemWrite req value tags => fun '((s, mem) as state) =>
        match sail_nonstandard_scalar_write_bytes req with
        | Some n =>
            let pa := ram_address req in
            if sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa n then
              let bytes := bv_to_little_endian (Z.of_nat n) 8 (bv_unsigned value) in
              let ram := mem_write_bytes (sail_main_ram mem) pa bytes in
              Some (inl None, (s, mkSailPhysicalMemory (sail_boot_rom mem) ram))
            else Some (inr tt, state)
        | None => sail_physical_effects cfg _ (SI.MemWrite req value tags) state
        end
    | SI.MemAddressAnnounce req => fun state =>
        match sail_nonstandard_scalar_write_bytes req with
        | Some _ => Some (tt, state)
        | None => sail_physical_effects cfg _ (SI.MemAddressAnnounce req) state
        end
    | eff => sail_physical_effects cfg _ eff
    end.

Lemma sail_physical_read_bytes_ram cfg mem pa n ram_only :
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa n = true ->
  sail_physical_read_bytes cfg mem pa n ram_only =
    Some (mem_read_bytes (sail_main_ram mem) pa n).
Proof.
  intro Hram. unfold sail_physical_read_bytes. now rewrite Hram.
Qed.

(** A size-three ordinary Data request selects the byte-range handler. *)
Lemma sail_nonstandard_scalar_size_three_is_recognized req :
  SI.MemReq.size req = 3%N ->
  SI.MemReq.num_tag req = 0%N ->
  SI.MemReq.access_kind req = ST.AK_Read (ST.Read_plain, ST.Load ST.Data) ->
  sail_nonstandard_scalar_read_bytes req = Some 3%nat.
Proof.
  intros Hsize Htag Hkind. unfold sail_nonstandard_scalar_read_bytes.
  rewrite Hkind, Htag, Hsize. reflexivity.
Qed.

Lemma sail_nonstandard_scalar_load_ram cfg s mem req n :
  sail_nonstandard_scalar_read_bytes req = Some n ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) (ram_address req) n = true ->
  sail_scalar_physical_effects cfg _ (SI.MemRead req) (s, mem) =
    Some (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_main_ram mem) (ram_address req) n)), Z_to_bv _ 0), (s, mem)).
Proof.
  intros Hsize Hram. cbn [sail_scalar_physical_effects].
  rewrite Hsize, sail_physical_read_bytes_ram by exact Hram. reflexivity.
Qed.

Lemma sail_nonstandard_scalar_store_ram cfg s mem req value tags n :
  sail_nonstandard_scalar_write_bytes req = Some n ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) (ram_address req) n = true ->
  sail_scalar_physical_effects cfg _ (SI.MemWrite req value tags) (s, mem) =
    Some (inl None, (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) (ram_address req)
        (bv_to_little_endian (Z.of_nat n) 8 (bv_unsigned value))))).
Proof.
  intros Hsize Hram. cbn [sail_scalar_physical_effects].
  now rewrite Hsize, Hram.
Qed.
