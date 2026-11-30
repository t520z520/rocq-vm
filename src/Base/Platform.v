From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions bitvector.tactics.
From RocqVM.Base Require Import Types.

Import ListNotations.
Open Scope Z_scope.

(** * Platform Configuration & Physical Memory Attributes (PMA) *)

Inductive MemType : Type :=
| MainMemory
| IOMemory.

Global Instance MemType_eq_dec : EqDecision MemType.
Proof. solve_decision. Defined.

Record PMAAttributes : Type := mkPMAAttributes {
  pma_mem_type       : MemType;
  pma_readable       : bool;
  pma_writable       : bool;
  pma_executable     : bool;
  pma_amo_supported  : bool;
  pma_lrsc_supported : bool;
  pma_pte_read       : bool;
  pma_pte_write      : bool;
}.

Record PMARegion : Type := mkPMARegion {
  pma_base  : paddr;
  pma_size  : Z;
  pma_attrs : PMAAttributes;
}.

Record PlatformConfig : Type := mkPlatformConfig {
  cfg_regions     : list PMARegion;
  cfg_mvendorid   : word64;
  cfg_marchid     : word64;
  cfg_mimpid      : word64;
  cfg_mhartid     : word64;
  cfg_rsrv_exp    : N;    (* Reservation set size = 2^cfg_rsrv_exp bytes; 3 for 8B *)
  cfg_wfi_is_nop  : bool;
}.

(** Check whether the half-open interval [addr, addr + len) lies completely
    inside a PMA region. *)
Definition pma_region_contains (r : PMARegion) (addr : paddr) (len : Z) : bool :=
  let a := bv_unsigned addr in
  let b := bv_unsigned (pma_base r) in
  bool_decide (b <= a /\ a + len <= b + pma_size r).

Fixpoint lookup_pma (regions : list PMARegion) (addr : paddr) (len : Z) : option PMAAttributes :=
  match regions with
  | [] => None
  | r :: rs =>
      if pma_region_contains r addr len then Some (pma_attrs r)
      else lookup_pma rs addr len
  end.

Definition pma_check_access
    (cfg : PlatformConfig) (addr : paddr) (w : AccessWidth) (acc : AccessType)
    (is_lrsc : bool) (is_ptw : bool) : option PMAAttributes :=
  if negb (paddr_valid addr) then None
  else
    match lookup_pma (cfg_regions cfg) addr (width_bytes_Z w) with
    | None => None
    | Some attrs =>
        let ok :=
          if is_ptw then pma_pte_read attrs && pma_readable attrs
          else if is_lrsc then
            match acc with
            | AccLoad  => pma_readable attrs && pma_lrsc_supported attrs
            | AccStore => pma_writable attrs && pma_lrsc_supported attrs
            | _ => false
            end
          else
            match acc with
            | AccFetch => pma_executable attrs
            | AccLoad  => pma_readable attrs
            | AccStore => pma_writable attrs
            | AccAMO   => pma_readable attrs && pma_writable attrs && pma_amo_supported attrs
            end
        in
        if ok then Some attrs else None
    end.

(** PMA attribute presets matching [config/rva20s64.json]. *)
Definition pma_rom_attrs : PMAAttributes :=
  mkPMAAttributes IOMemory true false false false false false false.

Definition pma_mmio_attrs : PMAAttributes :=
  mkPMAAttributes IOMemory true true false false false false false.

Definition pma_ram_attrs : PMAAttributes :=
  mkPMAAttributes MainMemory true true true true true true true.

(** Platform configuration matching [config/rva20s64.json] verbatim. *)
Definition sail_rva20s64_platform : PlatformConfig :=
  mkPlatformConfig
    [ mkPMARegion (Z_to_bv 64 0x1000)     0x1000     pma_rom_attrs
    ; mkPMARegion (Z_to_bv 64 0x02000000) 0x10000000 pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs
    ]
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    3%N false.

(** QEMU [virt]-style platform configuration (with PLIC, UART, virtio-blk in MMIO). *)
Definition virt_platform (hartid : Z) : PlatformConfig :=
  mkPlatformConfig
    [ mkPMARegion (Z_to_bv 64 0x1000)     0x1000     pma_rom_attrs
    ; mkPMARegion (Z_to_bv 64 0x02000000) 0x10000    pma_mmio_attrs (* CLINT *)
    ; mkPMARegion (Z_to_bv 64 0x0C000000) 0x04000000 pma_mmio_attrs (* PLIC *)
    ; mkPMARegion (Z_to_bv 64 0x10000000) 0x100      pma_mmio_attrs (* UART *)
    ; mkPMARegion (Z_to_bv 64 0x10001000) 0x1000     pma_mmio_attrs (* virtio-blk *)
    ; mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs  (* RAM *)
    ]
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 hartid)
    3%N false.
