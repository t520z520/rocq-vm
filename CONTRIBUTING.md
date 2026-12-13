# Contributing to rocq-vm

Run commands from the repository root in `nix develop`. The development
shell supplies Rocq, stdpp, Flocq and the pinned Sail libraries. The optional
index uses Python 3. No session-specific shell script is needed.

## Choose a check

| Change | Command | Scope |
| --- | --- | --- |
| Handwritten definitions | `tools/build model` | Local build of [the library](./_CoqProject), including Runner and FastMem. |
| Public interfaces | `tools/build example` | Library and [UART frame proof](examples/UartFrame.v). |
| Store publication or instruction fetch | `tests/semantics/check-aligned-store.sh` | Fresh build of the witness. Success means the counterexample **still exists**. |
| Sail proof | `tools/build proofs SeqMacro` | Build by module name or .vo path. Check a caller too. |
| Manifest changes | `tools/proof-index.py` | Resolve local imports and check membership. |
| All listed proofs | `tools/build proofs` | Large incremental build. For a clean check use a fresh checkout. |
| Extracted implementation | `nix run .#smoke` | [Runner integration](doc/validation/runner-and-tests.md). |

The build helper generates local Makefiles and uses one job by default.
Set `JOBS` for the available memory and workload. Large decoder proofs
can use several GiB each. Coordinate writers in a shared checkout so
two builds do not generate the same files or update the same objects.
Use the ignored `.build/` directory for local probes.

## Where a change belongs

- **Model.** Keep [src](src/README.md) independent of Sail. Use stdpp
  bitvectors, preserve the `FloatOps` parameter and derive CSR views and IRQ
  lines from their sources. Document any change to events, enabled transitions
  or observable state. Check the [runner](src/Exec/Runner.v) for affected
  computational counterparts and record any deliberate divergence.
- **Proofs.** Keep comparisons under [proofs](proofs/README.md). Add a new
  module to [the proof manifest](_CoqProject.proofs) in dependency order.
  See [the layout guide](proofs/SailEquiv/README.md) for directory mappings.
  `tools/proof-index.py --path SeqMacro` also locates modules without Rocq.
  State assumptions explicitly and avoid admitted goals or custom axioms.
  For claims about dependencies, inspect `Print Assumptions` on the actual
  theorem. A closed example does not certify unrelated proofs.
- **Reference.** Edit the [configuration](config/rocq-hart.json) or
  [generation recipe](flake.nix) when changing the pinned reference.
  `nix build .#rocq-sail-riscv-src` builds generated sources.
  `nix run .#gen-rocq` writes into [vendor](vendor/rocq-sail-riscv/).
  Review that diff before rebuilding against the updated library.
- **Evidence.** Put small checkable examples under `examples/`, behavior
  audits under [tests/semantics](tests/semantics/) and usage instructions
  in the [documentation](doc/README.md). Preserve the distinction between
  a theorem, a counterexample and one recorded execution.

For proof changes report the parent theorem, the premise removed or added,
the downstream check and any remaining gap. Update [current status](doc/dev/sail-equivalence-status.md)
only when the scope changes.
