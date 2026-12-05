(** * Physical-memory effects on the single-hart Sail board *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter.

Open Scope Z_scope.

Record SailPhysicalMemory := mkSailPhysicalMemory {
  sail_boot_rom : RomState;
  sail_main_ram : RamState
}.

Definition sail_physical_width (req : SI.MemReq.t) : option AccessWidth :=
  if N.eqb (SI.MemReq.num_tag req) 0 then bus_width (SI.MemReq.size req) else None.

Definition sail_physical_read_kind (req : SI.MemReq.t) : option (ReadKind * bool) :=
  match SI.MemReq.access_kind req with
  | ST.AK_Read (_, ST.Load ST.Data) => Some (RData, false)
  | ST.AK_Read (_, ST.Load ST.PageTableEntry) => Some (RPTW, false)
  | ST.AK_Read (_, ST.InstructionFetch tt) => Some (RFetch, false)
  | ST.AK_Read (_, ST.LoadReserved (_, _, ST.Data)) => Some (RData, true)
  | ST.AK_Read (_, ST.Atomic (_, _, _, ST.Data, ST.Data)) => Some (RData, true)
  | _ => None
  end.

Definition sail_physical_write_kind (req : SI.MemReq.t) : option (option bool) :=
  match SI.MemReq.access_kind req with
  | ST.AK_Write (ST.Write_plain, ST.Store ST.Data) => Some None
  | ST.AK_Write (_, ST.StoreConditional (_, _, ST.Data)) => Some (Some true)
  | ST.AK_Write (_, ST.Atomic (_, _, _, ST.Data, ST.Data)) => Some (Some true)
  | _ => None
  end.

Definition sail_physical_ram (cfg : VirtBoardConfig) (pa : paddr) (w : AccessWidth) :=
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa w.

Definition sail_physical_rom (cfg : VirtBoardConfig) (pa : paddr) (w : AccessWidth) :=
  range_contains (vb_rom_base cfg) (vb_rom_size cfg) pa w.

Definition sail_physical_read (cfg : VirtBoardConfig) (mem : SailPhysicalMemory)
    (pa : paddr) (width : AccessWidth) (ram_only : bool) : option (list byte) :=
  if sail_physical_ram cfg pa width then
    Some (mem_read_bytes (sail_main_ram mem) pa (width_bytes width))
  else if negb ram_only && sail_physical_rom cfg pa width then
    Some (mem_read_bytes (sail_boot_rom mem) pa (width_bytes width))
  else None.

(** The generated platform handles CLINT and SIG internally before emitting
    these effects. An ordinary physical request outside RAM and ROM receives
    the typed bus error. Unsupported effect kinds or tagged requests remain
    outside this adapter. Each conditional RAM write succeeds when issued.
    Reservation matching happens in the generated instruction before it issues
    a store-conditional request. *)
Definition sail_physical_effects (cfg : VirtBoardConfig) :
    effect_handler_on (ST.regstate * SailPhysicalMemory) :=
  with_registers_and_bus (fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * SailPhysicalMemory)) with
    | SI.MemRead req => fun '((s, mem) as state) =>
        match sail_physical_width req, sail_physical_read_kind req with
        | Some width, Some (_, ram_only) =>
            match sail_physical_read cfg mem (ram_address req) width ram_only with
            | Some bytes => Some (inl (Z_to_bv _ (little_endian_to_bv 8 bytes), Z_to_bv _ 0), state)
            | None => Some (inr tt, state)
            end
        | _, _ => None
        end
    | SI.MemWrite req value _ => fun '((s, mem) as state) =>
        match sail_physical_width req, sail_physical_write_kind req with
        | Some width, Some success =>
            let pa := ram_address req in
            if sail_physical_ram cfg pa width then
              let ram := apply_ram_write (sail_main_ram mem) (pa, width, Z_to_bv 64 (bv_unsigned value)) in
              Some (inl success, (s, mkSailPhysicalMemory (sail_boot_rom mem) ram))
            else Some (inr tt, state)
        | _, _ => None
        end
    | SI.MemAddressAnnounce req => fun state =>
        match sail_physical_width req, sail_physical_write_kind req with
        | Some _, Some _ => Some (tt, state)
        | _, _ => None
        end
    | SI.Barrier _ => fun state => Some (tt, state)
    | _ => fun _ => None
    end).

Lemma sail_physical_load_replies cfg s mem req width kind ram_only :
  sail_physical_width req = Some width ->
  sail_physical_read_kind req = Some (kind, ram_only) ->
  sail_physical_effects cfg _ (SI.MemRead req) (s, mem) =
    match sail_physical_read cfg mem (ram_address req) width ram_only with
    | Some bytes => Some (inl (Z_to_bv _ (little_endian_to_bv 8 bytes), Z_to_bv _ 0), (s, mem))
    | None => Some (inr tt, (s, mem))
    end.
Proof.
  intros Hwidth Hkind. cbn [sail_physical_effects with_registers_and_bus].
  now rewrite Hwidth, Hkind.
Qed.

Lemma sail_physical_load_ram cfg s mem req width kind ram_only :
  sail_physical_width req = Some width ->
  sail_physical_read_kind req = Some (kind, ram_only) ->
  sail_physical_ram cfg (ram_address req) width = true ->
  sail_physical_effects cfg _ (SI.MemRead req) (s, mem) =
    Some (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_main_ram mem) (ram_address req) (width_bytes width))),
      Z_to_bv _ 0), (s, mem)).
Proof.
  intros Hwidth Hkind Hram. rewrite (sail_physical_load_replies _ _ _ _ _ _ _ Hwidth Hkind).
  unfold sail_physical_read. now rewrite Hram.
Qed.

Lemma sail_physical_load_outside_board cfg s mem req width kind ram_only :
  sail_physical_width req = Some width ->
  sail_physical_read_kind req = Some (kind, ram_only) ->
  sail_physical_ram cfg (ram_address req) width = false ->
  sail_physical_rom cfg (ram_address req) width = false ->
  sail_physical_effects cfg _ (SI.MemRead req) (s, mem) = Some (inr tt, (s, mem)).
Proof.
  intros Hwidth Hkind Hram Hrom. rewrite (sail_physical_load_replies _ _ _ _ _ _ _ Hwidth Hkind).
  unfold sail_physical_read. now rewrite Hram, Hrom, andb_false_r.
Qed.
