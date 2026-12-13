# Documentation

## Use the model

Start with the [UART frame proof](../examples/UartFrame.v). Inverting a
`sys_step` whose event is `EvUartTx b` leaves only the UART transmit rule.
With `EvSilent`, the same argument would also have to handle hart activity,
DMA and timer ticks. Pick a relation that exposes what your property needs.

| I want to… | Read |
| --- | --- |
| Import the library, select a board and initialize state | [Rocq API](model/api-reference.md) |
| Reason about retirement, traps, translations or cache state | [Hart semantics](model/hart-isa.md) |
| Follow an MMIO request, add a device or identify interference | [Whole machine](model/machine-bus.md) |
| Navigate the implementation | [Source guide](../src/README.md) |

## Evaluate the evidence

- [Proof status](dev/sail-equivalence-status.md) states the hypotheses of the reset replay result.
  The [proof plan](dev/sail-equivalence-plan.md) defines the intended generalization.
- [Memory audit](validation/aligned-store.md) walks through a counterexample
  in the handwritten machine and links to a [MachCSL comparison](validation/machcsl-comparison.md).
- [Runner and tests](validation/runner-and-tests.md) explains how to execute
  binaries. [Recorded results](validation/verification-results.md) preserves
  historical measurements and the firmware log.

## Change the project

[Contributing](../CONTRIBUTING.md) covers builds and checks. The
[proof map](../proofs/README.md) links to definitions and theorem families.
The [handoff](dev/sail-equivalence-handoff.md) lists the next questions.

The [archive](archive/README.md) preserves previous plans, implementation
notes and session records. Use it to recover the rationale for a change.
