# Source guide

This directory contains the Rocq model, its machine composition, and the extracted execution support. Most definitions are written as relations so that a step can describe both the observed event and the before/after state. The fastest route through the implementation is to follow the dependencies below.

## Layers

| Directory | Role | Start here |
| --- | --- | --- |
| [`Base/`](Base/) | Shared bit-vector types, arithmetic helpers, and platform/PMA configuration. | [`Base/Types.v`](Base/Types.v), [`Base/Platform.v`](Base/Platform.v), [`Base/BitOps.v`](Base/BitOps.v) |
| [`ISA/`](ISA/) | Hart state, instruction decoding/execution, CSRs, protection and translation. | [`ISA/Hart.v`](ISA/Hart.v), then `Decode.v`, `CSR.v`, `PMP.v`, `Sv39.v` |
| [`Bus/`](Bus/) | Bus request/response interface and peripheral/memory relations. | [`Bus/Interface.v`](Bus/Interface.v), then `RAM.v`, `CLINT.v`, `PLIC.v`, `UART.v`, `VirtioBlk.v` |
| [`Machine/`](Machine/) | Board configuration, whole-machine state, routing, wiring, and system transition relation. | [`Machine/Virt.v`](Machine/Virt.v) |
| [`Exec/`](Exec/) | Extraction declarations, optimized memory support, and executable runner. | [`Exec/Runner.v`](Exec/Runner.v), [`Exec/FastMem.v`](Exec/FastMem.v), [`Exec/Extract.v`](Exec/Extract.v) |

## Reading the machine path

1. Read `Base/Types.v` for addresses, words, access widths, read kinds, and AMO operations. `Base/Platform.v` defines PMA regions and access attributes.
2. Read `ISA/Hart.v` for `HartState`, fetch/load/store chunk relations, instruction behavior, and `hart_step`. The hart step distinguishes internal computation from bus transactions. Translation and protection helpers are in `ISA/Sv39.v` and `ISA/PMP.v`.
3. Read `Bus/Interface.v` for `BusReq`, `BusResp`, `BusSlaveRel`, and sequential transaction execution. Then inspect a component's own inductive relation to learn supported widths, state effects, and fault cases.
4. Read `Machine/Virt.v` for `VirtBoardConfig`, `board_to_platform_cfg`, `SysState`, `init_sys_state`, IRQ derivation, RAM reservation snooping, `bus_route_step`, and `sys_step`.
5. Read `Exec/Runner.v` when following the executable runner. It defines computational counterparts and runner-specific state/dispatch logic; relation-to-runner claims belong to the relevant proof results, not just to similarly named functions.

The system relation is nondeterministic: it permits one hart, DMA, UART environment, or timer transition at a time. A list of bus transactions within one hart `HBus` outcome is sequenced by the bus relation. There is no global fairness or timing model in `sys_step`. More on these semantics and their proof boundary is in [`../doc/model/machine-bus.md`](../doc/model/machine-bus.md).

## Where to look by question

- **Which addresses route to which device?** `Machine/Virt.v`: `VirtBoardConfig`, `qemu_virt_config`, `sail_*_config`, `board_to_platform_cfg`, `req_in_range`, and `bus_route_step`.
- **What does a device access do?** The selected `Bus/*.v` relation (`ram_bus_step`, `clint_profile_step`, `plic_bus_step`, `uart_bus_step`, `blk_bus_step` or `sail_sig_bus_step`).
- **How are external interrupts delivered?** `Machine/Virt.v`: `device_irq_mask`, `effective_plic`, `derive_irqs`; device output functions are in the corresponding component file.
- **How do loads/stores reach the bus?** `ISA/Hart.v`: fetch and memory chunk relations, scalar read/write ranges, and `hart_step` bus outcomes. Follow the selected transaction through `bus_txns_step` and `bus_route_step`.
- **What is actually proved?** Inspect theorem statements and proof scripts under `proofs/` or `tests/semantics/`. A definition describes behavior; it does not prove that behavior agrees with an external ISA model or device implementation.
- **How is the fast runner implemented?** `Exec/Runner.v`, plus `Exec/FastMem.v`. Compare with the relational definitions and inspect the correspondence theorem before relying on semantic equivalence.

## Practical notes

The `.v` files are the source. Generated `.vo`, `.vos`, `.vok`, `.glob`, and `.aux` files are build artifacts and are not an alternate implementation. Imports use the `RocqVM.*` logical namespace; project build configuration is in the repository-level `_CoqProject` and Makefiles. The repository documentation index is [`../doc/README.md`](../doc/README.md).
