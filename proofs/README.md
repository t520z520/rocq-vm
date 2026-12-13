# Navigating the Sail comparison

[Browse the proof directories](SailEquiv/README.md) by subject and role.
All directories share the logical namespace `RocqVMProofs.SailEquiv`.
Use the mappings in [the proof manifest](../_CoqProject.proofs) instead
of the old single `-Q proofs RocqVMProofs` flag. For one theorem, follow
its premises back to their definitions.

## From a schedule to one instruction

1. **Replay.** [Register replay](SailEquiv/Replay/Registers/ScalarAccessExactBoardRegisterReplayFpMemory.v)
   constructs a matching run from reset. Read [the assumptions](../doc/dev/sail-equivalence-status.md)
   before using its safety corollary.
2. **Coverage.** [Mixed cases](SailEquiv/Replay/Composition/ScalarAccessExactBoardMixedObservedReplay.v)
   selects a source matcher. Follow one disjunct and look for the proof
   establishing its conditions from actual inputs.
3. **Board.** [Physical effects](SailEquiv/Core/Bus/SailScalarPhysicalBus.v) and
   [MMIO projection](SailEquiv/Board/Invariants/BoardMmioTrace.v) determine what the
   schedule observes. [Clock choices](SailEquiv/Boundary/Schedules/MacroScheduleResultTicks.v)
   specify the tick condition at each result.
4. **Instruction.** [Bare profiles](SailEquiv/Boundary/Macros/StepEquiv.v) and
   [an ALU proof](SailEquiv/Boundary/Macros/StepEquiv_OpImmRHart.v) show a smaller setting.
   For a device store compare the [C.SW body](SailEquiv/Compressed/Memory/CompressedBareSigStoreBody.v)
   and [retirement](SailEquiv/Compressed/Memory/CompressedBareSigStoreRetire.v).
5. **Semantics.** [Handwritten macro](SailEquiv/Boundary/Macros/SeqMacro.v),
   [Sail macro](SailEquiv/Boundary/Macros/SailMacro.v) and [state relation](SailEquiv/Core/State/HartStateEquiv.v)
   define the comparison. [SailBridge](SailEquiv/Core/Sail/SailBridge.v) adapts
   values and FP operations. [SailRun](SailEquiv/Core/Sail/SailRun.v) interprets effects.

## Follow other questions

| Question | Modules |
| --- | --- |
| Which steps reproduce a direct macro? | [DirectRelaxedMacro](SailEquiv/Boundary/Relaxed/DirectRelaxedMacro.v), [DirectRelaxedSailBoundary](SailEquiv/Boundary/Relaxed/DirectRelaxedSailBoundary.v) |
| What if fetch or translation caches differ? | [ICacheBoundary](SailEquiv/Memory/Caches/ICacheBoundary.v), [TlbBoundaryPolicy](SailEquiv/Memory/Caches/TlbBoundaryPolicy.v) |
| When can a store be observed? | [StoreBuffer](SailEquiv/Memory/Ram/StoreBuffer.v), [RamDrain](SailEquiv/Memory/Ram/RamDrain.v), [two-hart audit](../tests/semantics/AlignedStoreAudit.v) |
| How are runs composed? | [MacroSchedule](SailEquiv/Boundary/Schedules/MacroSchedule.v), [result ticks](SailEquiv/Boundary/Schedules/MacroScheduleResultTicks.v) |

## Inspect the graph

From the repository root inside `nix develop`, run

```sh
tools/proof-index.py ScalarAccessExactBoardRegisterReplayFpMemory
tools/proof-index.py --pending
tools/proof-index.py --path SeqMacro
tools/build proofs SeqMacro
```

The build helper also resolves an old flat target such as
`proofs/SailEquiv/SeqMacro.vo`. Regenerate the local Makefile with the
helper after switching layouts. For editor integration, use the combined
`.CoqProject.current` produced by the helper. An older checkout may leave
incompatible compiled objects. If Rocq reports inconsistent assumptions,
rebuild the affected target and its prerequisites from source in a clean
checkout before interpreting it as a failure of a theorem.

The index uses `rocq dep` for direct file dependencies. An import does
not imply a particular lemma was used. Search for the lemma name in its
callers. Unlisted files may be experiments or unfinished work. Their
presence on disk says nothing about whether they compile.

[Build guide](../CONTRIBUTING.md) · [Open questions](../doc/dev/sail-equivalence-handoff.md)
