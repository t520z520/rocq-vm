# Navigating the Sail comparison

The logical namespace is `RocqVMProofs.SailEquiv`. The sources keep their
module paths so existing imports and proof scripts continue to work.
[The proof manifest](../_CoqProject.proofs) selects build members. To
understand a result, start at a theorem and follow its premises back to the
definitions.

## From a schedule to one instruction

1. **Replay.** [Register replay](SailEquiv/ScalarAccessExactBoardRegisterReplayFpMemory.v)
   constructs a matching run from reset. Read [the assumptions](../doc/dev/sail-equivalence-status.md)
   before using its safety corollary.
2. **Coverage.** [Mixed cases](SailEquiv/ScalarAccessExactBoardMixedObservedReplay.v)
   selects a source matcher. Follow one disjunct and look for the proof
   establishing its conditions from actual inputs.
3. **Board.** [Physical effects](SailEquiv/SailScalarPhysicalBus.v) and
   [MMIO projection](SailEquiv/BoardMmioTrace.v) determine what the
   schedule observes. [Clock choices](SailEquiv/MacroScheduleResultTicks.v)
   specify the tick condition at each result.
4. **Instruction.** [Bare profiles](SailEquiv/StepEquiv.v) and
   [an ALU proof](SailEquiv/StepEquiv_OpImmRHart.v) show a smaller setting.
   For a device store compare the [C.SW body](SailEquiv/CompressedBareSigStoreBody.v)
   and [retirement](SailEquiv/CompressedBareSigStoreRetire.v).
5. **Semantics.** [Handwritten macro](SailEquiv/SeqMacro.v),
   [Sail macro](SailEquiv/SailMacro.v) and [state relation](SailEquiv/HartStateEquiv.v)
   define the comparison. [SailBridge](SailEquiv/SailBridge.v) adapts
   values and FP operations. [SailRun](SailEquiv/SailRun.v) interprets effects.

## Follow other questions

| Question | Modules |
| --- | --- |
| Which steps reproduce a direct macro? | [DirectRelaxedMacro](SailEquiv/DirectRelaxedMacro.v), [DirectRelaxedSailBoundary](SailEquiv/DirectRelaxedSailBoundary.v) |
| What if fetch or translation caches differ? | [ICacheBoundary](SailEquiv/ICacheBoundary.v), [TlbBoundaryPolicy](SailEquiv/TlbBoundaryPolicy.v) |
| When can a store be observed? | [StoreBuffer](SailEquiv/StoreBuffer.v), [RamDrain](SailEquiv/RamDrain.v), [two-hart audit](../tests/semantics/AlignedStoreAudit.v) |
| How are runs composed? | [MacroSchedule](SailEquiv/MacroSchedule.v), [result ticks](SailEquiv/MacroScheduleResultTicks.v) |

## Inspect the graph

From the repository root inside `nix develop`, run

```sh
tools/proof-index.py ScalarAccessExactBoardRegisterReplayFpMemory
tools/proof-index.py --pending
tools/build proofs proofs/SailEquiv/SeqMacro.vo
```

The index uses `rocq dep` for direct file dependencies. An import does
not imply a particular lemma was used. Search for the lemma name in its
callers. Unlisted files may be experiments or unfinished work. Their
presence on disk says nothing about whether they compile.

[Build guide](../CONTRIBUTING.md) · [Open questions](../doc/dev/sail-equivalence-handoff.md)
