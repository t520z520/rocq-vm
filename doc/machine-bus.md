# Whole-Machine `virt` Composition & Bus Specification

This document specifies how multiple RVA20S64 + Ztso harts, Boot ROM (DTB), physical RAM, interrupt controllers, and MMIO/DMA peripherals are composed into a QEMU `virt`-style machine (`src/Bus/` and `src/Machine/Virt.v`).

---

## 1. Single-Source Board Configuration & Per-Instance DTB

Rather than hardcoding one board layout in the bus router, the machine is parameterized by a single configuration record `VirtBoardConfig`:
- Specifies hart count, base address and size of every region (Boot ROM/DTB, CLINT, PLIC, UART, `virtio-blk`, Main RAM), PLIC IRQ source IDs, and `LR/SC` reservation granule.
- **`qemu_virt_config (num_harts : nat) (ram_size : Z)`** is a concrete instance matching QEMU's `virt` board.
- **`board_to_platform_cfg`** automatically derives every hart's `PlatformConfig` (PMA table) from `VirtBoardConfig`, guaranteeing the bus router and hart PMA checks can never drift out of sync.

### Per-Instance Device Tree Blob (DTB)
Each machine instance carries its own DTB bytes (`init_sys_state bcfg entry_pc dtb_bytes ram_init disk_init disk_sectors`):
- The DTB is loaded into the read-only Boot ROM (`sys_rom`) at `vb_dtb_addr` (`0x1000` on `qemu_virt_config`).
- Following the standard RISC-V boot convention, each hart initializes in `PrivM` with `x10 (a0) = hartid` and `x11 (a1) = dtb_addr`.
- The hardware semantics does not parse FDT binary format; verifying that `dtb_bytes` accurately encodes `bcfg` is a clean precondition for upper-level OS boot proofs.

---

## 2. Cartesian-Product State Space (`SysState`)

The whole-machine state space is the **strict Cartesian product** of independent component states, with no cross-component state duplication:

```coq
Record SysState := {
  sys_harts : gmap nat HartState;  (* Multi-hart array *)
  sys_rom   : RomState;            (* Read-only Boot ROM / per-instance DTB *)
  sys_ram   : RamState;            (* Byte-granular physical RAM *)
  sys_clint : ClintState;          (* msip[], mtime, mtimecmp[] *)
  sys_plic  : PlicState;           (* Priorities, enables, pending, claimed, threshold *)
  sys_uart  : UartState;           (* NS16550A registers + TX/RX FIFOs *)
  sys_blk   : VirtioBlkState;      (* VirtIO-MMIO v2 registers, Virtqueue, disk image, DMA FSM *)
}.
```

---

## 3. Default `qemu_virt_config` Address Map & PMA Layout

| Physical Address Range | Component | PMA Properties |
| :--- | :--- | :--- |
| `0x0000_1000` – `0x0000_FFFF` | Boot ROM / DTB | `IOMemory`, R (read-only) |
| `0x0200_0000` – `0x0200_FFFF` | CLINT | `IOMemory`, RW, non-idempotent |
| `0x0C00_0000` – `0x0FFF_FFFF` | PLIC | `IOMemory`, RW, `claim` read has side effects |
| `0x1000_0000` – `0x1000_00FF` | UART0 (NS16550A, IRQ 10) | `IOMemory`, RW, RBR read has side effects |
| `0x1000_1000` – `0x1000_1FFF` | `virtio-blk` (VirtIO-MMIO v2, IRQ 1) | `IOMemory`, RW, `QueueNotify` triggers DMA |
| `0x8000_0000` – `0x8000_0000 + ram_size` | Main RAM | `MainMemory`, RWX, supports AMO/LRSC/PTE |

---

## 4. Unified Relational Bus Protocol

**Design rationale**: Both **Load** and **Store** (as well as **AMO**) are modeled uniformly as **state-transition relations**, not pure functions. Real MMIO reads mutate device state:
- Reading the UART Receiver Buffer Register (RBR) pops a byte from the RX FIFO and may deassert the RX interrupt.
- Reading the PLIC `claim` register atomically claims the highest-priority pending interrupt and clears its pending bit.

```coq
Inductive BusReq :=
| BusLoad  (addr : paddr) (width : AccessWidth) (kind : ReadKind)
| BusStore (addr : paddr) (width : AccessWidth) (data : word64)
| BusAMO   (addr : paddr) (width : AccessWidth) (op : AmoOp) (data : word64).

Inductive BusResp :=
| BusOk    (rdata : word64)
| BusFault.

Definition BusSlaveRel (S : Type) := BusReq -> S -> BusResp -> S -> Prop.
```

### RAM as a Special Slave (Proved Read Purity & Frame Condition)

Physical RAM (`src/Bus/RAM.v`) implements the exact same `BusSlaveRel` interface and provides two proved foundational lemmas:
1. `ram_load_pure`: `ram_bus_step base size (BusLoad a w k) m (BusOk v) m' -> m' = m`.
2. `ram_store_frame`: `ram_bus_step base size (BusStore a w d) m (BusOk v) m'` leaves every byte outside `[a, a + width)` unchanged.

---

## 5. Symmetric Bus Masters (Harts & DMA)

DMA-capable peripherals are first-class bus masters **symmetric to harts**:

```coq
Inductive BusMaster :=
| MasterHart (hid : nat)
| MasterVirtioBlk.
```

- **Harts** issue bus transactions for fetches, Sv39 page-table walks, non-forwarded loads, MMIO accesses, atomics (`LR`/`SC`/`AMO`), and `Ztso` Store Buffer drains.
- **`virtio-blk`** (`src/Bus/VirtioBlk.v`) acts symmetrically as both an **MMIO slave** (at `0x1000_1000`) and a **DMA master** (`blk_dma_step` autonomously issues `BusLoad`/`BusStore` requests to RAM to read Virtqueue descriptors/buffers, transfer 512-byte sectors, and update the Used Ring).

---

## 6. Cross-Component Wiring & `LR/SC` Snooping

Because `SysState` is a pure Cartesian product, cross-component hardware wires live in the bus synthesizer (`src/Machine/Virt.v`):

### 6.1 Combinational Interrupt Wiring (`derive_irqs`)

Interrupt signals are combinational wires, never duplicated mutable state inside `HartState`:
- `uart_irq_out` and `blk_irq_out` latch into PLIC pending bits (`effective_plic`).
- Before each hart transition, `derive_irqs bcfg sys hid : IrqLines` computes `(msip, mtip, meip, seip)` from CLINT and `effective_plic` and passes it as a read-only input to `hart_step`.

### 6.2 Bus Write Snooping (`snoop_all_harts`)

Whenever `bus_route_step` commits **any** write (`BusStore` or `BusAMO`) to `MainMemory`—whether from another hart's Store Buffer drain, another hart's `AMO`/`SC`, or `MasterVirtioBlk`'s DMA write—it runs `snoop_all_harts`:
- Any hart holding `hart_reservation = Some raddr` whose 8-byte reservation set overlaps `[addr, addr + width)` has its `hart_reservation` cleared to `None` (excluding same-hart normal stores per `invalidate_on_same_hart_store = false`).

---

## 7. Whole-Machine Small-Step Relation (`sys_step`)

```coq
Inductive SysEvent :=
| EvSilent
| EvUartTx (b : byte)
| EvUartRx (b : byte).

Inductive sys_step (bcfg : VirtBoardConfig) : SysState -> SysEvent -> SysState -> Prop :=
| Sys_HartInternal   (* A hart takes an HInternal step *)
| Sys_HartBus        (* A hart takes an HBus step (including Ztso Store Buffer drains) *)
| Sys_DmaBus         (* virtio-blk issues a symmetric DMA BusLoad/BusStore *)
| Sys_UartTx         (* UART transmits one byte from TX FIFO -> EvUartTx *)
| Sys_UartRx         (* External environment injects one byte into RX FIFO -> EvUartRx *)
| Sys_ClintTick      (* CLINT mtime increments by 1 *)
.
```
