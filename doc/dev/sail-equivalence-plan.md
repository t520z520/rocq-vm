# What agreement with Sail would mean

**Both general targets remain open.** See the [current results](sail-equivalence-status.md)
for the restricted theorems and the [proof map](../../proofs/README.md) for code.

## Compare one instruction boundary at a time

Consider an aligned word store to RAM. Sail can write a word in one event.
The handwritten hart can retire with four bytes in a FIFO. After all four
drains the two memories may agree even though the traces have different
lengths. A cache hit can likewise remove a fetch from the bus trace. Comparing
raw transactions would reject these matches. Comparing only the final PC
would miss a write to the wrong address.

Use a common board, an agreed translation policy, a related initial state and
the same clock and interrupt inputs. Compare architectural state, RAM bytes,
observable MMIO requests and responses in order, and the outcome of the
instruction, trap or wait. Include both sides of any visible fault. Exclude
internal cache activity and the subdivision of successful ordinary RAM accesses
from the observation. This is the intended contract. Individual theorems
below it may establish only some components.

| Side | How a round is formed |
| --- | --- |
| [Handwritten](../../proofs/SailEquiv/Boundary/Macros/SeqMacro.v) | Start with an empty buffer. Select an architectural action, route its bus batch and drain the resulting buffer. Cache eviction alone cannot count as an instruction. |
| [Sail](../../proofs/SailEquiv/Boundary/Macros/SailMacro.v) | Interpret `try_step` against an effect handler and apply `tick_clock` when the selected policy requires it. The returned boolean describes waiting. |
| [Boundary](../../proofs/SailEquiv/Core/State/HartStateEquiv.v) | `R_hart` relates PC, privilege, registers, CSRs, counters, PMP, waiting and boundary conditions. Supply memory, reservation, cache and board obligations separately where needed. |

A schedule must say when the clock ticks, including on idle WFI and trap
rounds. The unrestricted Sail macro allows skipping the tick. A result about
one policy cannot be reused for all policies without another argument.

## Target 1 — Sequential correspondence in both directions

For each pair of related clean boundaries on the single-hart Sail board,
match every permitted Sail round with a handwritten sequential round and
conversely. Require equal observations and related next boundaries so the
argument can be iterated. Match executable RAM and fetched bytes, selected
translation slots, reservation policy, board inputs and the clock schedule.
For example, the [TLB collision witness](../../proofs/SailEquiv/Memory/Caches/TlbBoundaryPolicy.v)
shows why retaining a union of past translations can admit an extra choice
after a direct-mapped replacement.

## Target 2 — Sail executions admitted by the relaxed hart

Given an in-scope sequential Sail run, exhibit a sequence of relaxed
handwritten steps with matching observations at the chosen boundaries.
This direction would let a universal safety property proved over those
relaxed observations apply to the Sail run. It does not justify transferring
a Sail-only proof to all relaxed schedules.

The [direct-to-relaxed bridge](../../proofs/SailEquiv/Boundary/Relaxed/DirectRelaxedSailBoundary.v)
uses a direct match as a premise. Constructing that match for arbitrary
in-scope inputs is the central remaining obligation.

## Trust and scope

- The [Sail configuration](../../config/rocq-hart.json) represents one hart.
  The [generation recipe](../../flake.nix) specializes reservation handling
  and the step code. Consult the pinned export when stating a comparison.
- [SailFloatOps](../../proofs/SailEquiv/Core/Sail/SailBridge.v) uses Sail's abstract
  FP primitives. [FlocqFloatOps](../../src/ISA/FloatFlocq.v) supplies the
  concrete arithmetic specification for the handwritten machine. Agreement
  using shared primitives leaves their identification with Flocq open.
- Neither target establishes multi-hart hardware coverage. That would require
  an inclusion from the relevant hardware executions into the model, with
  explicit memory-order, device and environmental assumptions. The
  [aligned-store audit](../validation/aligned-store.md) illustrates
  why observing intermediate states changes the question.
- Executable runner refinement is a separate claim about computation,
  scheduling and extraction. It is not a premise for using the relations.
