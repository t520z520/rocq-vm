# Sail proof status

**Conditional replay from reset is available.** The two [general targets](sail-equivalence-plan.md)
are open. The key distinction is between replaying a schedule whose rounds
satisfy a predicate and proving that every in-scope execution satisfies it.

## Read the replay theorem

Start with [the actual-tick theorem](../../proofs/SailEquiv/Replay/Registers/ScalarAccessExactBoardRegisterReplayFpMemory.v#L53).
It fixes a single-hart Sail board, initial RAM and disk, reset hart, configured
Sail state and physical memory. Given a Sail schedule, the theorem constructs
a destination and observations for a synchronized register schedule.

| Required evidence | Why it matters |
| --- | --- |
| Every round satisfies [the mixed input predicate](../../proofs/SailEquiv/Replay/Composition/ScalarAccessExactBoardMixedObservedReplay.v#L901) | A new instruction lemma contributes to replay only when its case reaches the matcher. The disjunction alone says nothing about exhaustiveness. |
| Each input has `exit_wait = false` or the Sail hart is active | This restricts which externally requested wakeups can be used. |
| `Forall2 macro_input_ticks_at_result inputs rounds` | Each requested clock policy must agree at the result actually returned. |

The [safety corollary](../../proofs/SailEquiv/Replay/Registers/ScalarAccessExactBoardRegisterReplayFpMemory.v#L85)
also assumes an initial invariant and a proof that each allowed relaxed
round preserves it and satisfies a safety predicate on outcome and board
MMIO. It returns safety for the matching labels and traces, a final
boundary and the final invariant. The caller supplies the software property.

## Other useful results

| Result | Scope to retain |
| --- | --- |
| [Base ALU](../../proofs/SailEquiv/Boundary/Macros/StepEquiv_OpImmRHart.v) and [register ALU](../../proofs/SailEquiv/Boundary/Macros/StepEquiv_RegALURHart.v) | Full hart relation under specific Bare, quiescent profiles. Inspect fetch, privilege and counter premises before reuse. |
| [C.SW to SIG](../../proofs/SailEquiv/Compressed/Memory/CompressedBareSigStoreRetire.v) | A matched compressed fetch and specific register routes. Check dispatcher integration separately. |
| [RAM drain](../../proofs/SailEquiv/Memory/Ram/RamDrain.v) | Final memory after draining. Intermediate readers can still observe [tearing](../validation/aligned-store.md). |
| [Direct macro replay](../../proofs/SailEquiv/Boundary/Relaxed/DirectRelaxedMacro.v) | Reproduces a direct macro using relaxed steps. This leaves the Sail-to-direct match to the caller. |

## How to audit progress

Follow a theorem into the caller that consumes it. Record the hypothesis
removed, any replacement hypotheses, the observed result and the exact
build performed. Counting proof files, tactic branches or successful test
programs does not measure remaining semantic coverage.

[Build and inspect dependencies](../../proofs/README.md) ·
[Next work](sail-equivalence-handoff.md) · [Earlier records](../archive/README.md)
