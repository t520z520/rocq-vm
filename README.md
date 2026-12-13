# rocq-vm

Handwritten small-step operational semantics of a QEMU `virt`-style multi-hart RISC-V machine in Rocq 9.1, **featuring an extensible bus synthesizer and a non-SC memory model**. The design targets `RVA20S64 + Priv v1.12 + Ztso + Sstc + B`.

**Memory model caveat.** The current byte drains allow a second hart to observe a partially published aligned store. See the [checked counterexample](doc/validation/aligned-store.md) and [MachCSL comparison](doc/validation/machcsl-comparison.md).

## Highlights

- **Single-Hart RISC-V ISA (`src/ISA/`)**:
  - RV64I, M (`Zmmul`), A (`Zaamo`, `Zalrsc`), F & D (**Flocq** IEEE-754 arithmetic via parameterized `FloatOps`), C (`Zca`, `Zcd`), **B** (`Zba`, `Zbb`, `Zbs`), `Zicsr`, `Zicntr`, `Zifencei`, `Zicclsm` (misaligned scalar splitting), Privileged ISA 1.12 (`M`/`S`/`U`, `Sstc` `stimecmp` / `menvcfg.STCE`), 16-entry `PMP`, `Sv39` + `Svade`.
  - Explicit micro-architectural relaxations: byte-granular FIFO store buffer, non-deterministic abstract TLB (`SFENCE.VMA`), and non-deterministic abstract I-Cache (`FENCE.I`).
  - Zero custom axioms (`hart_step` and `sys_step` are closed under the global context).
- **QEMU `virt` Whole-Machine Bus Synthesizer (`src/Bus/`, `src/Machine/Virt.v`)**:
  - Single-source `VirtBoardConfig` deriving both bus routing and per-hart PMA tables, plus per-instance DTB loaded into Boot ROM (`0x1000`).
  - Strict Cartesian-product `SysState` composing multi-hart arrays, Boot ROM, byte-granular RAM (with proved `ram_load_pure` and `ram_store_frame`), CLINT, PLIC, NS16550A UART0, and VirtIO-MMIO v2 `virtio-blk` (with symmetric DMA bus master).
  - Combinational interrupt wiring (`IrqLines`) and bus write snooping for `LR/SC` reservation invalidation.
- **Sail equivalence proofs ([`proofs/SailEquiv/`](proofs/SailEquiv/README.md))**
  - The handwritten model is independent of Sail. A separate proof development compares instruction-boundary behavior with the generated single-hart reference.
  - [Conditional replay from reset](doc/dev/sail-equivalence-status.md) is available. General sequential equivalence and inclusion of Sail executions in the relaxed model remain open.
- **Native OCaml Runner & UART Test Suites (`src/Exec/`, `runner/`, `tests/`)**
  - The optional extracted runner uses native OCaml `Bytes.t` and `Int64.t` for fast memory and bitvector operations.
  - [Recorded results](doc/validation/verification-results.md) include **27/27** `riscv-tests` over UART0 (no HTIF), **362/362** `riscv-arch-test` v4 against Sail signatures, and **OpenSBI v1.8** boot output with the `virt` DTB.

## Model Architecture

The model separates instruction execution from the machine that answers its
bus requests. Each layer exposes a relation that can be used directly in a
Rocq theorem.

| Layer | Relation | What a step establishes |
| --- | --- | --- |
| [Hart](src/ISA/Hart.v) | `hart_step cfg irqs mtime h event h'` | Given platform settings, interrupt lines and time, the hart can move from `h` to `h'` with an internal event or a list of bus transactions. |
| [Bus](src/Bus/Interface.v) | `bus_txns_step` | Each request and response agrees with the selected slave relation. Device state flows from one transaction to the next, so even reads can have side effects. |
| [Machine](src/Machine/Virt.v) | `sys_step board sys event sys'` | One hart, DMA master, UART environment action or timer tick advances the system. The board derives interrupt lines and routes requests using the current device state. |

**Where can another hart intervene?** A hart's entire `HBus` list runs in
one system transition. A buffered RAM store, however, can retire before its
bytes reach RAM. Each drain is a separate transition, so another hart or DMA
master can run between drains. Instruction fetch also has its own local
cache, which can retain stale bytes until eviction or a local `FENCE.I`.

**Which event should a proof observe?** Use `hart_step_labeled` to distinguish
retirement, traps, waiting and internal maintenance. At the machine level,
a write to the UART transmit register queues a byte. A later `EvUartTx`
event emits it. The [UART example](examples/UartFrame.v) proves that this
second transition preserves RAM and every hart's state.

## Proof Architecture

The [Sail comparison](proofs/README.md) connects two descriptions of a
single hart. Sail's `try_step` emits monadic effects. The handwritten model
relates states through inductive rules. The comparison uses **instruction
boundaries** because equivalent RAM updates can have different bus traces.

1. **Relate states and interpret effects.** [`R_hart`](proofs/SailEquiv/Core/State/HartStateEquiv.v)
   relates the PC, registers, privilege, CSRs, counters, PMP and wait state.
   [`SailRun`](proofs/SailEquiv/Core/Sail/SailRun.v) interprets Sail effects
   against a chosen handler. The comparison uses Sail's FP primitives through
   `FloatOps`. Agreement with the concrete Flocq implementation remains separate.
2. **Match one instruction.** The [handwritten macro](proofs/SailEquiv/Boundary/Macros/SeqMacro.v)
   starts with an empty store buffer, takes an architectural action and drains
   pending writes. The [Sail macro](proofs/SailEquiv/Boundary/Macros/SailMacro.v)
   runs `try_step` with an explicit clock policy. For a word store, compare
   final RAM bytes while retaining observable MMIO order and trap outcomes.
3. **Compose a schedule.** The [case matcher](proofs/SailEquiv/Replay/Composition/ScalarAccessExactBoardMixedObservedReplay.v)
   supplies per-round matches for covered inputs. The [reset replay theorem](proofs/SailEquiv/Replay/Registers/ScalarAccessExactBoardRegisterReplayFpMemory.v)
   chains them under explicit wakeup and tick conditions. Its safety corollary
   requires the caller to prove an invariant for the relaxed rounds.

The [general proof goals](doc/dev/sail-equivalence-plan.md) are sequential
correspondence in both directions and inclusion of Sail executions in the
relaxed hart model. Even a complete single-hart match would leave concurrent
hardware behavior and peripheral conformance as separate obligations.

## Quick Start

```bash
nix build                            # Typecheck the handwritten library
nix develop -c tools/build example    # Check the UART frame proof
```

See [Runner and tests](doc/validation/runner-and-tests.md) for executable
examples and [Contributing](CONTRIBUTING.md) for targeted Sail proof builds.

## Documentation

- [Documentation index](doc/README.md)
- **Specification** — [Hart ISA](doc/model/hart-isa.md) · [Machine and bus](doc/model/machine-bus.md)
- **Usage & Interfaces** — [Rocq API](doc/model/api-reference.md) · [Runner and tests](doc/validation/runner-and-tests.md)
- **Verification** — [Recorded results](doc/validation/verification-results.md) · [Sail proof plan](doc/dev/sail-equivalence-plan.md) · [Current status](doc/dev/sail-equivalence-status.md)
- **Development** — [Source guide](src/README.md) · [Proof navigation](proofs/README.md) · [Contributing](CONTRIBUTING.md)
