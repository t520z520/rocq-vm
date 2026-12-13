# Continuing the Sail proofs

Read the [status](sail-equivalence-status.md) and [target statements](sail-equivalence-plan.md)
first. Use the [proof map](../../proofs/README.md) to find imports and consumers.
The [historical queue](../archive/sail-equivalence-handoff.md) is frozen.

## Work that advances a target

| Question | Starting point | Useful completion criterion |
| --- | --- | --- |
| Can a new case enter reset replay? | [C.SW retirement](../../proofs/SailEquiv/Compressed/Memory/CompressedBareSigStoreRetire.v) and [mixed matcher](../../proofs/SailEquiv/Replay/Composition/ScalarAccessExactBoardMixedObservedReplay.v) | Derive the case from source inputs and exercise it through a parent replay theorem. Check that the input is satisfiable. |
| Which stores need extra cache evidence? | [Raw integer dispatch](../../proofs/SailEquiv/Sources/Integer/ScalarAccessBoardExactPmaSourceRawIntegerMemory.v) and [repairable schedules](../../proofs/SailEquiv/ExactPma/Composition/ScalarAccessBoardExactPmaCacheRepairableSchedule.v) | Derive the post-store cache condition or state precisely what cannot be derived. |
| Which direction was proved? | [Direct match](../../proofs/SailEquiv/Boundary/Relaxed/DirectRelaxedSailBoundary.v) | Identify the supplied witness. Check the reverse sequential direction separately. |
| What if store draining changes? | [Memory audit](../validation/aligned-store.md) | Check publication atomicity, byte forwarding, MMIO order, partial faults and reservation snooping. Revisit the sequential macro and its relaxed simulation. |
| Which files enter the build? | `tools/proof-index.py --pending` | Review each candidate against a caller, typecheck its dependencies and register it only after checking the relevant parent. |

## Working with large Sail terms

- Inspect `misa` before simplifying extension guards. In this export the M
  and Zca checks can read state.
- For deep decode matches, abstract the residual tail before reducing
  earlier arms. See [division decoding](../../proofs/SailEquiv/Isa/Integer/MulEquiv_DivComposition.v)
  and [FP loads](../../proofs/SailEquiv/Scalar/FloatingPoint/ScalarAccessFpLoadDecode.v).
- For CSR execution, compose smaller `sail_run_bind` lemmas for access,
  reads and writes. See [plain CSR writes](../../proofs/SailEquiv/Isa/Registers/CsrEquiv_PlainRw.v).
- Evaluate closed projections before rewriting symbolic states. Expanding
  a complete register file or memory map can dominate compilation.

Use [the build guide](../../CONTRIBUTING.md) for shared-tree coordination.
Keep this page about open questions. Move resolved conclusions to the status
page and leave per-session transcripts out of the reading path.
