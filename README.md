# rocq-vm

A handwritten, relational RISC-V machine in Rocq for reasoning about systems
software. Its two main interfaces are [`hart_step`](src/ISA/Hart.v), which
describes what one hart can do, and [`sys_step`](src/Machine/Virt.v), which
composes harts, memory, devices and their environment on a QEMU `virt`-style board.

**The research question** is whether a small relational model can make
firmware, kernel and driver proofs easier to write and maintain while retaining
a checkable connection to Sail. The model can be used without importing Sail.
A separate [proof development](proofs/README.md) compares their behavior at
instruction boundaries.

## Why the choice of relation matters

Suppose a driver writes to a UART. The hart issues a bus request, the device
updates its transmit queue, and the environment can later emit a byte.
These are different observations. A proof about a successful register write
does not establish that the byte eventually leaves the machine.

[The first example](examples/UartFrame.v) proves that a UART transmit event
leaves RAM and all harts unchanged in that system step. It works for any
floating-point implementation. To check it from the repository root with Nix flakes enabled, run

```sh
nix develop -c tools/build example
```

For just the Rocq library, run `nix build`. The [OCaml runner](doc/validation/runner-and-tests.md)
is optional. Neither command builds the full Sail proof development.

## Model and evidence

| Question | Where to start |
| --- | --- |
| What can a hart execute? | [RV64 instruction semantics](doc/model/hart-isa.md), including M/S/U, PMP, Sv39, floating point, store buffering and noncoherent instruction fetch |
| Where can other harts or DMA interleave? | [Board, bus and scheduling](doc/model/machine-bus.md) |
| What agrees with Sail? | [Conditional replay from reset and open obligations](doc/dev/sail-equivalence-status.md). General sequential equivalence and inclusion in the relaxed model remain open. |
| What has run on the extracted implementation? | [Recorded smoke, architectural and OpenSBI runs](doc/validation/verification-results.md) |

**Known limitation for shared memory.** A second hart can read `0x44` while
an aligned store of `0x11223344` drains into a zero word. The
[three-step counterexample](doc/validation/aligned-store.md) starts
from a specified state. Reachability from reset is open. Do not assume
atomic publication of aligned stores or infer Ztso conformance.

## How small is the model?

At revision `8c32c5a`, the Rocq files under [src](src/README.md) totalled
8,345 lines, including 1,295 lines of execution support. The
[vendored Sail reference](vendor/rocq-sail-riscv/) totalled 129,886 lines,
including its support file. These counts include comments and blank lines.
The two trees cover different scopes and exclude the correspondence proofs.
The roughly 15.6× difference measures source size. The effect on the cost
of verifying software remains a research question.

[Documentation](doc/README.md) · [Contributing](CONTRIBUTING.md) ·
[License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
