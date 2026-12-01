# Formal Model Interface & Usage Guide (`RocqVM` API)

This guide explains **how to import and use the `rocq-vm` formal model in Rocq proofs** (OS kernels, M-mode firmware, device drivers, or ISA refinement proofs), and records the **key engineering insights** embedded in the interfaces so they are not lost during future development.

---

## 1. Importing `RocqVM` in Downstream Rocq Files

All handwritten modules live under logical prefix `RocqVM` (`-Q src RocqVM` in `_CoqProject`):

```coq
(* Single-hart ISA semantics + complete axiom-free Flocq IEEE-754 instance *)
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast Decode IntArith FloatOps FloatFlocq PMP CSR Sv39 Hart.

(* Whole-machine QEMU virt bus synthesizer & devices *)
From RocqVM.Bus Require Import RAM CLINT PLIC UART VirtioBlk.
From RocqVM.Machine Require Import Virt.
```

> **Axiom hygiene**:
> - `hart_step` and `sys_step` are **closed under the global context** (0 axioms).
> - `FlocqFloatOps` uses only standard `Stdlib.Reals` classical axioms pulled in by Flocq itself—zero custom axioms, zero `Admitted`.
> - Nothing in `src/` depends on the generated `Riscv.*` Sail files.

---

## 2. Single-Hart Interface (`RocqVM.ISA.Hart`)

### 2.1 Choosing the Floating-Point Instance (`FloatOps`)

`hart_step` is parameterized by a typeclass `{F : FloatOps}`:
- **For real systems verification**: Import `RocqVM.ISA.FloatFlocq`. Its `Global Instance FlocqFloatOps : FloatOps` is automatically picked up, giving full IEEE-754 binary32/binary64 arithmetic, single-rounding FMA, `fsqrt`, and exact 5-bit `fflags` (with after-rounding tininess `UF`).
- **For Sail comparison proofs**: Select `SailFloatOps` explicitly from `RocqVMProofs.SailEquiv.SailBridge` (for example `@hart_step SailFloatOps`). It shares Sail's FP kernel axioms and is not the production Flocq implementation. The [checked results, build instructions, and remaining gaps](./dev/sail-equivalence-status.md) describe what the comparison currently establishes.

### 2.2 Top-Level Hart Transition Relation

```coq
Inductive HartEvent : Type :=
| HInternal
| HBus (txns : list BusTxn).

Inductive hart_step `{FloatOps}
  (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
  : HartState -> HartEvent -> HartState -> Prop
```

**Parameters**:
- `cfg : PlatformConfig` — Physical memory attributes (PMA), hardware IDs (`mvendorid`, `marchid`, `mimpid`, `mhartid`), reservation granule (`cfg_rsrv_exp = 3` for 8 bytes), and `cfg_wfi_is_nop`.
- `irqs : IrqLines` — Combinational external interrupt pins (`irq_msip`, `irq_mtip`, `irq_meip`, `irq_seip`), passed read-only rather than duplicated in `HartState`.
- `mtime : word64` — Platform real-time clock (exposed via the `time` CSR `0xC01` when enabled by `mcounteren`/`scounteren`).

### 2.3 Key `HartState` Accessors & Invariants to Remember

- **General registers (`hart_xregs`)**: Always access via `read_xreg` / `write_xreg` (enforces `x0 = 0`).
- **Floating-point registers (`hart_fregs`)**: Raw `bv 64` (not Flocq floats). Single-precision values are NaN-boxed via `box_f32` / `unbox_f32`. Writing an FPR via `write_freg` automatically sets `mstatus.FS := Dirty` (`11`) and updates `mstatus.SD`.
- **Derived CSR views**: `sstatus`, `sie`, `sip`, `frm`, and `fflags` are computed by `get_sstatus`, `get_sie`, `get_sip`, and `csr_fcsr` slices. Do not add duplicate mutable fields for them.
- **Relaxation states**:
  - `hart_sbuf : list StoreBufEntry` — Byte-granular `Ztso` FIFO Store Buffer (`sb_addr`, `sb_byte`). Drains head-first via `Step_SbufDrain`; bypassed by byte-level forwarding (`sbuf_overlay_bytes`) on `MainMemory` loads; forced empty before `IOMemory` accesses, `LR`/`SC`/`AMO`, `FENCE` (when `pred.W` and `succ.R/W/O`), `FENCE.I`, and `SFENCE.VMA`.
  - `hart_tlb : gset TlbEntry` — Non-deterministic abstract Sv39 TLB. Evictable via `Step_TlbEvict`; invalidated in all 4 modes by `sfence_vma_filter` on `SFENCE.VMA`.
  - `hart_icache : gmap paddr byte` — Non-deterministic abstract I-Cache. Evictable via `Step_ICacheEvict`; cleared to `∅` on `FENCE.I`.

---

## 3. Whole-Machine `virt` Interface (`RocqVM.Machine.Virt`)

### 3.1 Board Configuration & Machine Instantiation

Every machine instance is defined by a `VirtBoardConfig`, an entry PC, its own **DTB byte list**, initial RAM, and initial disk image:

```coq
Definition my_cfg : VirtBoardConfig :=
  qemu_virt_config 2%nat (128 * 1048576).  (* 2 harts, 128 MiB RAM *)

Definition my_sys0 : SysState :=
  init_sys_state my_cfg
    (Z_to_bv 64 0x80000000)   (* entry_pc *)
    my_dtb_bytes              (* loaded into Boot ROM at vb_dtb_addr = 0x1000 *)
    my_ram_init               (* loaded via load_bytes_at *)
    my_disk_init              (* gmap Z byte backing virtio-blk *)
    my_disk_sectors.          (* capacity in 512-byte sectors *)
```

**Why this matters**:
- `board_to_platform_cfg my_cfg hid` derives every hart's PMA table from `my_cfg`, so bus address routing and hart PMA checks can never diverge.
- `init_hart_state` sets `priv = PrivM`, `x10 (a0) = hid`, and `x11 (a1) = vb_dtb_addr`, matching the standard RISC-V boot ABI expected by OpenSBI and Linux/xv6.

### 3.2 Top-Level Machine Transition Relation

```coq
Inductive SysEvent : Type :=
| EvSilent
| EvUartTx (b : byte)
| EvUartRx (b : byte).

Inductive sys_step `{FloatOps} (bcfg : VirtBoardConfig)
  : SysState -> SysEvent -> SysState -> Prop
```

Its 6 constructors cleanly separate all system-level behaviors:
- `Sys_HartInternal`: Hart takes an `HInternal` step (interrupt entry, WFI wake, TLB/I-Cache eviction).
- `Sys_HartBus`: Hart takes an `HBus txns` step (instruction execution **or** `Step_SbufDrain`); `bus_txns_step` routes each transaction and snoops all RAM writes to invalidate overlapping `LR/SC` reservations on other harts.
- `Sys_DmaBus`: `virtio-blk` acts symmetrically as a bus master (`MasterVirtioBlk`), issuing one DMA `BusLoad`/`BusStore` to RAM and snooping all harts' `LR/SC` reservations on DMA writes.
- `Sys_UartTx` / `Sys_UartRx`: Host console observes a transmitted byte (`EvUartTx b`) or injects an input byte (`EvUartRx b`).
- `Sys_ClintTick`: Advances platform `mtime` by 1.

### 3.3 Built-In Device & RAM Lemmas

- `RocqVM.Bus.RAM.ram_load_pure`: Proves `BusLoad` on RAM leaves `RamState` unchanged.
- `RocqVM.Bus.RAM.ram_store_frame`: Proves `BusStore` on RAM leaves every byte outside `[addr, addr + width)` unchanged.
- `RocqVM.Bus.Interface.bus_txns_step`: Composes a `list BusTxn` sequentially over any `BusSlaveRel`.
