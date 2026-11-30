# Whole-Machine `virt` Composition & Bus Specification

This document specifies how multiple RVA20S64 + Ztso harts, physical memory, interrupt controllers, and MMIO/DMA peripherals are composed into a QEMU `virt`-style machine.

---

## 1. Cartesian-Product State Space (`SysState`)

The whole-machine state space is the **strict Cartesian product** of independent component states, with no cross-component state duplication:

```coq
Record SysState := {
  sys_harts : gmap HartId HartState;  (* Multi-hart array *)
  sys_ram   : RamState;               (* Physical RAM + Boot ROM / DTB *)
  sys_clint : ClintState;             (* msip[], mtime, mtimecmp[] *)
  sys_plic  : PlicState;              (* Priorities, enables, pending, threshold, claim *)
  sys_uart  : UartState;              (* NS16550A registers + TX/RX FIFOs *)
  sys_blk   : VirtioBlkState;         (* VirtIO-MMIO registers, Virtqueue, disk image, DMA FSM *)
}.
```

---

## 2. Physical Address Map & PMA Layout

The default `virt` platform configuration maps physical addresses as follows (parameterized via `PlatformConfig` so the hart core remains decoupled from any single board layout):

| Physical Address Range | Component | PMA Properties |
| :--- | :--- | :--- |
| `0x0000_1000` – `0x0000_1FFF` | Boot ROM / DTB | `IOMemory`, R (read-only) |
| `0x0200_0000` – `0x0200_FFFF` | CLINT | `IOMemory`, RW, non-idempotent |
| `0x0C00_0000` – `0x0FFF_FFFF` | PLIC | `IOMemory`, RW, `claim` read has side effects |
| `0x1000_0000` – `0x1000_00FF` | UART (NS16550A) | `IOMemory`, RW, RBR read has side effects |
| `0x1000_1000` – `0x1000_1FFF` | `virtio-blk` (VirtIO-MMIO) | `IOMemory`, RW, `QueueNotify` write triggers DMA |
| `0x8000_0000` – `0xFFFF_FFFF` | Main RAM | `MainMemory`, RWX, supports AMO/LRSC/PTE |

---

## 3. Unified Relational Bus Protocol

**Design rationale**: Both **Load** and **Store** (as well as **AMO**) are modeled uniformly as **state-transition relations**, not pure functions. Real MMIO reads mutate device state:
- Reading the UART Receiver Buffer Register (RBR) pops a byte from the RX FIFO and may deassert the RX interrupt.
- Reading the PLIC `claim` register atomically claims the highest-priority pending interrupt and clears its pending bit.

```coq
Inductive BusReq :=
| BusLoad  (addr : paddr) (width : AccessWidth) (kind : ReadKind)
| BusStore (addr : paddr) (width : AccessWidth) (data : bv 64)
| BusAMO   (addr : paddr) (width : AccessWidth) (op : AmoOp) (data : bv 64).

Inductive BusResp :=
| BusOk    (rdata : bv 64)
| BusFault.

(* Every slave device implements: *)
(* dev_bus_step : BusReq -> DevState -> BusResp -> DevState -> Prop *)
```

### RAM as a Special Slave (Read Purity & Frame Condition)

Physical RAM implements the exact same `dev_bus_step` interface, augmented with two foundational propositions:
1. **Read purity**: `ram_bus_step (BusLoad a w k) m (BusOk v) m' -> m' = m`.
2. **Frame condition**: `ram_bus_step (BusStore a w d) m (BusOk _) m'` leaves every byte outside `[a, a + width)` unchanged.

---

## 4. Symmetric Bus Masters (Harts & DMA)

DMA-capable peripherals are first-class bus masters **symmetric to harts**:

```coq
Inductive BusMaster :=
| MasterHart (hid : HartId)
| MasterVirtioBlk.
```

- **Harts** issue bus transactions for fetches, Sv39 page-table walks, non-forwarded loads, MMIO accesses, atomics (`LR`/`SC`/`AMO`), and `Ztso` Store Buffer drains.
- **`virtio-blk`** acts symmetrically as both a **slave** (handling MMIO register accesses at `0x1000_1000`) and a **master** (independently issuing `BusLoad` and `BusStore` requests to RAM to read Virtqueue descriptors/buffers, transfer block data, and update the Used Ring).

---

## 5. Cross-Component Wiring & `LR/SC` Snooping

Because `SysState` is a pure Cartesian product, cross-component hardware wires live in the bus synthesizer:

### 5.1 Combinational Interrupt Wiring (`IrqLines`)

Interrupt signals are combinational wires, never duplicated mutable state inside `HartState`:

```coq
Record IrqLines := {
  irq_msip : bool;  (* CLINT software interrupt for hid *)
  irq_mtip : bool;  (* CLINT timer: mtime >= mtimecmp[hid] *)
  irq_meip : bool;  (* PLIC M-mode context for hid *)
  irq_seip : bool;  (* PLIC S-mode context for hid *)
}.
```

Before each hart transition, the bus synthesizer computes `derive_irqs sys hid : IrqLines` from `(sys_clint, sys_plic, sys_uart, sys_blk)` and passes it as a read-only input to `hart_step`.

### 5.2 Bus Write Snooping for `LR/SC` Reservation Invalidation

Whenever the bus synthesizer commits **any** write (`BusStore` or `BusAMO`) to `MainMemory`—whether from another hart's Store Buffer drain, another hart's `AMO`/`SC`, or `MasterVirtioBlk`'s DMA write—it runs `snoop_invalidate_reservations`:

- Any hart holding `hart_reservation = Some raddr` whose 8-byte reservation set overlaps `[addr, addr + width)` has its `hart_reservation` cleared to `None` (excluding same-hart normal stores per `invalidate_on_same_hart_store = false`).

---

## 6. Whole-Machine Small-Step Relation `sys_step`

```coq
Inductive SysEvent :=
| EvSilent
| EvUartTx (b : bv 8)
| EvUartRx (b : bv 8).

Inductive sys_step : SysState -> SysEvent -> SysState -> Prop :=
| Sys_HartInternal   (* A hart takes a purely internal step *)
| Sys_HartBus        (* A hart takes a bus step; synthesizer routes txns & snoops writes *)
| Sys_HartSbufDrain  (* A hart drains its Ztso Store Buffer head to RAM & snoops writes *)
| Sys_DmaBus         (* virtio-blk issues a DMA BusLoad/BusStore to RAM & snoops writes *)
| Sys_DeviceStep     (* CLINT mtime tick, UART external RX/TX, or virtio-blk internal progress *)
.
```
