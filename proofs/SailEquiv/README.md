# Sail comparison modules

Start with the [replay theorem and its premises](../README.md) to follow
one complete argument. For a particular lemma, run
`tools/proof-index.py --path ModuleName` from the repository root.
A path from the old flat tree also works.

## What belongs where

| Area | Role |
| --- | --- |
| [Core](Core/) | Sail effect interpreter, register bridges, state relation and physical bus adapters |
| [Isa](Isa/) | Instruction families, decode and execution, CSR and trap rules |
| [Memory](Memory/) | RAM, store buffer, fetch, caches and Sv39 |
| [Boundary](Boundary/) | Instruction macros, schedule combinators and the direct-to-relaxed simulation |
| [Foundation](Foundation/) | Shared scalar, board and exact-PMA prerequisites of the boundary, fetch and translation proofs |
| [Scalar](Scalar/) | Individual access semantics, local execution, protection and instruction cases |
| [Board](Board/) | Lift local results to a board, its devices, register invariants and dispatchers |
| [ExactPma](ExactPma/) | Access and fault cases under the exact physical memory attributes, including split accesses and composition |
| [Clint](Clint/) | Timer device access widths, alignment and translated fragments |
| [Translated](Translated/) | Translation-dependent routing to RAM, ROM, the Sail interrupt generator (SIG) and other devices |
| [Compressed](Compressed/) | Compressed memory operations on the configured board, including CLINT and translated cases |
| [Sources](Sources/) | Match raw or compressed source inputs to cases on the exact board |
| [Observations](Observations/) | Establish observable outcomes of matched cases by instruction or device family |
| [Replay](Replay/) | Assemble registers, clock, waits and board observations across a schedule |
| [Reset](Reset/) | Concrete executions and certificates starting at reset |
| [Runner](Runner/) | Correspondence results for the optional executable implementation |

The directories describe proof roles. A higher-level theorem can be in a
different directory from the lemmas it consumes. For instance, the
[direct-to-relaxed result](Boundary/Relaxed/DirectRelaxedSailBoundary.v)
uses the [Sail interpreter](Core/Sail/SailRun.v) and
[macro definitions](Boundary/Macros/SeqMacro.v). The [build manifest](../../_CoqProject.proofs)
orders individual modules by their actual imports. Do not assume the table
is a build order.

## The shared foundation

Three modules identify the shared portion of the board argument.

- [Exact board boundary](Foundation/ExactPma/ScalarAccessBoardExactPmaBoundary.v)
- [Fetch totality](Foundation/ExactPma/ScalarAccessBoardExactPmaFetchTotal.v)
- [Translation reflection](Foundation/ExactPma/ScalarAccessBoardExactPmaTranslationReflect.v)

At migration, these modules and their transitive imports spanned 300
proof files. The 117 scalar, board and exact-PMA files in that set were
grouped in `Foundation/`. Reusable ISA, memory, macro and core modules
remain with their subjects. When extending the shared argument, check
the callers before promoting a specialized lemma into this directory.

## Adding a module

Choose an existing leaf by the theorem's role. Use a unique file stem
across the entire tree. Every leaf maps to `RocqVMProofs.SailEquiv` so
existing imports such as `From RocqVMProofs.SailEquiv Require Import SeqMacro.`
still work. If you introduce a directory, give it its own non-overlapping
`-Q` entry in the manifest. Avoid putting modules in both a mapped directory
and a mapped descendant.

Insert the source path after its dependencies and before its first consumer.
Run `tools/proof-index.py ModuleName` to check mappings, membership and
order, then `tools/build proofs ModuleName` to compile the module. Check
at least one relevant consumer when a statement or interface changes.
