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

Record PlatformConfig : Type := BuildPlatformConfig {
  cfg_regions     : list PMARegion;
  cfg_mvendorid   : word64;
  cfg_marchid     : word64;
  cfg_mimpid      : word64;
  cfg_mhartid     : word64;
  cfg_rsrv_exp    : N;    (* Reservation set size = 2^cfg_rsrv_exp bytes; 3 for 8B *)
  cfg_wfi_is_nop  : bool;
  cfg_allow_spurious_sc_failure : bool;
  cfg_sail_scalar_access : bool;
}.

Definition mkPlatformConfig regions mvendorid marchid mimpid mhartid
    rsrv_exp wfi_is_nop : PlatformConfig :=
  BuildPlatformConfig regions mvendorid marchid mimpid mhartid
    rsrv_exp wfi_is_nop true false.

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

Definition pma_check_range
    (cfg : PlatformConfig) (addr : paddr) (len : Z) (acc : AccessType)
    (is_lrsc : bool) (is_ptw : bool) : option PMAAttributes :=
  if negb (paddr_valid addr) then None
  else
    match lookup_pma (cfg_regions cfg) addr len with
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

Definition pma_check_access
    (cfg : PlatformConfig) (addr : paddr) (w : AccessWidth)
    (acc : AccessType) (is_lrsc is_ptw : bool) : option PMAAttributes :=
  pma_check_range cfg addr (width_bytes_Z w) acc is_lrsc is_ptw.

(** PMA attribute presets matching [config/rocq-hart.json]. *)
Definition pma_rom_attrs : PMAAttributes :=
  mkPMAAttributes IOMemory true false false false false false false.

Definition pma_mmio_attrs : PMAAttributes :=
  mkPMAAttributes IOMemory true true false false false false false.

Definition pma_ram_attrs : PMAAttributes :=
  mkPMAAttributes MainMemory true true true true true true true.

(** Platform configuration matching [config/rocq-hart.json] verbatim. *)
Definition sail_rva20s64_platform : PlatformConfig :=
  mkPlatformConfig
    [ mkPMARegion (Z_to_bv 64 0x1000)     0x1000     pma_rom_attrs
    ; mkPMARegion (Z_to_bv 64 0x02000000) 0x10000000 pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs
    ]
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    3%N false.


(** The sequential Sail runtime never injects a spurious SC failure.
    Keep the general architectural model available for relaxed inclusion. *)
Definition sail_rva20s64_exact_sc_platform : PlatformConfig :=
  let cfg := sail_rva20s64_platform in
  BuildPlatformConfig (cfg_regions cfg) (cfg_mvendorid cfg)
    (cfg_marchid cfg) (cfg_mimpid cfg) (cfg_mhartid cfg)
    (cfg_rsrv_exp cfg) (cfg_wfi_is_nop cfg) false (cfg_sail_scalar_access cfg).
