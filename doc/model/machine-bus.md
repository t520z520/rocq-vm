# Machine bus and `virt` composition

This document describes the executable relations in [`src/Machine/Virt.v`](../../src/Machine/Virt.v) and the component models in [`src/Bus/`](../../src/Bus/). It distinguishes model behavior from properties established by named proofs: the machine definition is a small-step specification, not by itself a proof of QEMU compatibility or of end-to-end software behavior.

## Bus request and response

[`Interface.v`](../../src/Bus/Interface.v) defines `BusReq` as `BusLoad`, `BusStore`, and `BusAMO`, with physical address, access width, and (for loads) read kind where applicable. A slave is described by `BusSlaveRel S := BusReq -> S -> BusResp -> S -> Prop`. A response is `BusOk word64` or `BusFault`. The before/after state in the relation permits reads with side effects. `bus_txns_step` executes a list of request/response pairs in order, threading the machine state from one transaction to the next.

The interface does not itself specify arbitration, request ordering between masters, retries, or a timing protocol. Those questions are represented by the machine's transition relation, described below.

## Board configuration and address map

`VirtBoardConfig` supplies hart count, region bases and sizes, interrupt source numbers, CLINT profile, reservation exponent, and whether the Sail profile is active. `qemu_virt_config num_harts ram_size` selects the QEMU-style map below. `board_to_platform_cfg` builds each hart's PMA regions from that same record: ROM is read-only, peripheral apertures are MMIO, and RAM has RAM attributes. This derivation avoids maintaining a second hard-coded PMA map, but the record does not validate that configured ranges are mutually disjoint or otherwise sensible.

| Region | QEMU-style base and size | Modeled access notes |
| --- | --- | --- |
| Boot ROM | `0x1000`, `0xF000` | Loads only; stores and AMOs fault. Initial DTB bytes are placed at `vb_dtb_addr` (the default is `0x1000`). |
| CLINT | `0x02000000`, `0x10000` | MSIP, MTIMECMP and MTIME registers; profile-specific access behavior. |
| PLIC | `0x0C000000`, `0x04000000` | 32-bit aligned accesses; claim reads and complete writes update state. |
| UART0 | `0x10000000`, `0x100` | Byte accesses; FIFO and register behavior, IRQ source 10. |
| virtio block | `0x10001000`, `0x1000` | 32-bit aligned MMIO accesses; IRQ source 1. |
| RAM | `0x80000000`, configured `ram_size` | Byte-addressed load/store and W4/W8 AMO. |

The default constants are in `virt_config_with_clint`; verify the selected configuration rather than assuming this table applies to `sail_clint_virt_config` or `sail_rva20s64_board_config`. The Sail board uses one hart, a different CLINT aperture/profile, and the Sail interrupt generator in place of UART, PLIC, and virtio MMIO. Its PMA also includes the SIG aperture.

`init_sys_state` accepts caller-provided DTB bytes, RAM state, disk byte map, and disk capacity. It loads the DTB bytes into ROM; it does not parse or validate the FDT or establish that its contents describe the selected board. Initial harts start in machine privilege at the supplied entry PC, with `a0 = hartid` and `a1 = vb_dtb_addr`.

## State and routing

`SysState` is a record containing a hart map plus separate ROM, RAM, CLINT, PLIC, UART, virtio-block, and Sail SIG states. Device state is not copied into hart state; IRQ lines are computed from the component states when a hart transition is formed.

`bus_route_step` selects a slave based on whether the full access width fits in that region (`range_contains`). It has clauses for ROM, CLINT, PLIC, UART, virtio, RAM, and the conditional Sail SIG, followed by an unmapped-address fault. A matched aperture can itself return `BusFault`, for example for an unsupported width or AMO. Because the relation has one clause per region, overlapping configured ranges can admit multiple routes; configuration disjointness is not proved here.

Successful RAM writes and AMOs route through the reservation snooper. For each hart, writes overlapping its configured reservation granule clear its reservation. The implementation exempts a same-hart ordinary `BusStore`; AMOs, writes by another hart, and DMA writes are not exempt. Faulting RAM requests leave the hart map unchanged. This is a modeled LR/SC invalidation rule; the code does not establish a complete hardware coherence protocol.

## Component behavior

- **RAM and ROM** ([`RAM.v`](../../src/Bus/RAM.v)): memory is a `gmap paddr byte`; reads and writes are little-endian. An absent byte reads as zero. RAM accepts in-range loads and stores, and W4/W8 AMOs; unsupported AMOs or out-of-range operations fault. ROM accepts in-range loads only. `ram_load_pure` proves that a successful RAM load leaves the memory map unchanged. `ram_store_frame` proves that a successful store preserves each byte outside the written interval, subject to its no-address-wrap premise.
- **CLINT** ([`CLINT.v`](../../src/Bus/CLINT.v)): state holds per-hart MSIP and MTIMECMP maps plus MTIME. Missing MSIP defaults false and missing MTIMECMP defaults to all ones. `clint_tick` increments MTIME modulo the word width. Timer IRQ is the unsigned comparison `mtime >= mtimecmp`. QEMU profile accesses expose the modeled registers; the Sail hart-zero profile narrows the accepted register/width combinations.
- **PLIC** ([`PLIC.v`](../../src/Bus/PLIC.v)): state tracks priorities, pending and claimed bitmaps, enables and thresholds. Source IRQs are latched by `effective_plic`; source 0 is suppressed and claimed sources are masked from pending. Contexts `2*hid` and `2*hid+1` feed M and S external IRQs. A 32-bit aligned claim read chooses the enabled pending source with strictly greatest priority above threshold (lowest ID wins a tie), clears its pending bit and marks it claimed. A completion write clears the addressed claimed bit.
- **UART** ([`UART.v`](../../src/Bus/UART.v)): byte-wide 16550-like register model with RX/TX lists and interrupt-enable/control/divisor state. Reading RBR pops one received byte when available; writing THR queues a transmit byte. Separate environment transitions inject RX bytes and remove transmitted bytes, producing `EvUartRx`/`EvUartTx` events. The model is not a cycle-accurate serial device.
- **virtio block** ([`VirtioBlk.v`](../../src/Bus/VirtioBlk.v)): a 32-bit MMIO slave plus a DMA state machine. Queue notification can set a pending kick when queue 0 is ready. `blk_dma_step` models individual bus transactions to inspect the available ring and descriptor chain, transfer data between a byte-map disk image and guest memory, then update status/used-ring information and interrupt status. DMA is restricted to what those transition constructors describe; this is not a general virtio implementation or an IOMMU model.
- **Sail SIG** ([`SailInterruptGenerator.v`](../../src/Bus/SailInterruptGenerator.v)): separate profile-specific interrupt-generator state and MMIO relation, wired directly to the hart IRQ inputs for the Sail board.

Device register maps and accepted widths are defined by the component relations. In particular PLIC and virtio reject non-W4 MMIO accesses, UART rejects non-W1 accesses, and CLINT behavior depends on its profile. Do not infer that every register read is pure: PLIC claim and UART RBR are explicit examples of state-changing reads.

## Interrupt derivation

`derive_irqs` is a pure function of the board and current machine state. For the ordinary profile it computes device IRQ bits from UART and virtio, latches them into an `effective_plic` view, and derives each hart's MSIP, MTIP, MEIP and SEIP lines from CLINT and PLIC contexts. The PLIC state stored in `SysState` is updated by an actual PLIC bus transaction; `effective_plic` is the derived view used for IRQ calculation and for PLIC routing. In the Sail profile, the hart receives CLINT lines and SIG lines directly. These are combinational model inputs, not independently scheduled IRQ state.

## Small-step scheduling and proof boundary

`sys_step` is an inductive, nondeterministic one-transition relation. A step may be one hart internal transition, one hart bus batch (`HBus txns`, whose listed transactions are processed sequentially), one virtio DMA bus transaction, one UART environment transmit, one UART environment receive, or one CLINT tick. There is no central scheduler, fairness premise, fixed priority, or guarantee that any enabled transition is eventually selected. The model also does not assign physical cycle counts to these alternatives.

The harts use `hart_step` in the ordinary profile and `hart_step_direct` in the Sail profile. The hart relation decides when internal work or a bus transaction batch is exposed; `bus_txns_step` then routes that batch. The DMA relation exposes one `(request, response)` pair per step. Thus the model can express interleavings between harts, DMA, environment actions, and timer ticks, but does not choose a unique execution trace.

The named foundational bus proofs visible in `src/Bus/RAM.v` are `ram_load_pure` and `ram_store_frame`. They are local RAM lemmas; neither proves whole-machine correctness, device conformance, bus arbitration, progress, OS boot, nor equivalence with a physical/QEMU platform. Other repository proofs may establish narrower properties; consult the proof source and theorem statement for their exact assumptions and conclusion. This document makes no broader proof claim.

## Source map

For the state and routing definitions start with [`src/Machine/Virt.v`](../../src/Machine/Virt.v). For request types and transaction sequencing see [`src/Bus/Interface.v`](../../src/Bus/Interface.v). Component relations are in the files linked above; hart-side fetch, translation, store buffering and bus exposure are in [`src/ISA/Hart.v`](../../src/ISA/Hart.v). The executable runner has separate implementations in [`src/Exec/Runner.v`](../../src/Exec/Runner.v); do not assume every executable optimization is definitionally the same thing as the relational specification without consulting the relevant correspondence result.

## Adding a device

Use UART as a small example of a slave with read side effects. The bus
interface is reusable, while the board enumerates its devices explicitly.

1. Define the device state, reset value and request relation in `src/Bus/`.
   Specify allowed widths, alignment, invalid offsets and which reads consume data.
   List the file before `Virt.v` in [the project manifest](../../_CoqProject).
2. Add the aperture to `VirtBoardConfig`, select PMA attributes in
   `board_to_platform_cfg` and check for overlap in each profile. Update the
   [device tree](../../tests/virt.dts) if guest software should discover it.
3. Thread the new state through `SysState`, reset and every state reconstruction.
   Add a routing rule and exclude its aperture from `Route_Unmapped`.
   For interrupts, update the wiring. A DMA master also needs a scheduling
   rule and reservation snooping on successful writes.
4. Check the first and last valid transfers, a crossing transfer, side effects
   and fault behavior. Prove what remains unchanged, as in the
   [UART example](../../examples/UartFrame.v). Check the runner separately
   if it exposes the new device.
