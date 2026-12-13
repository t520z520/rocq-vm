# A second hart can observe part of an aligned store

Run `tests/semantics/check-aligned-store.sh` inside `nix develop`. Success
reproduces the counterexample. The script compiles its dependencies and the
witness from source in a temporary directory, then reports assumptions.
For a comparison with an independent model see [MachCSL](machcsl-comparison.md).

## Three system steps

Both programs execute in Bare M mode. Their disjoint code words are present in
RAM and in the corresponding instruction caches. The buffers start empty.
The data address is 0x80000000 and the initial word is zero.

| System step | Action | Data word in RAM |
|---|---|---|
| 1 | Hart 0 retires `sw a0,0(a1)` with a0 = 0x11223344 | 0 |
| 2 | Hart 0 drains the first byte | 0x00000044 |
| 3 | Hart 1 retires `lw a2,0(a1)` and obtains 0x44 | 0x00000044 |

[AlignedStoreAudit.v](../../tests/semantics/AlignedStoreAudit.v) proves
`aligned_sw_torn_lw` using the real decoder, instruction rules, RAM bus,
reservation snooping and three `sys_step` transitions on a two-hart QEMU
virt board. The proof is parametric in FloatOps. It starts at the explicit
state defined in the test. Reachability from `init_sys_state` remains open.

The [ISA load/store rules](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html#load-and-store-instructions)
guarantee atomic naturally aligned scalar loads and stores. Neither the old
word nor the new word equals 0x44. This is a counterexample to aligned
atomicity over these admitted machine states. It affects proofs about shared
flags, pointers and locks. It does not by itself refute sequential trace
inclusion, which can choose to drain the entire word before the next read.

In [Hart.v](../../src/ISA/Hart.v), `StoreChunk_RamOk` calls
`sbuf_enqueue_bytes`, losing the store boundary. `StepUsing_SbufDrain`
publishes a W1 write. [Virt.v](../../src/Machine/Virt.v) lets another hart
step between drains. [RamDrain.v](../../proofs/SailEquiv/Memory/Ram/RamDrain.v) proves
equal final memory after the full drain. It makes no claim about intermediate
readers. Byte forwarding is compatible with atomic publication.

## Recommended proof order

1. Preserve a store boundary at enqueue. Drain one aligned RAM chunk per
   machine step, either by a width-preserving transaction or by an indivisible
   batch of existing byte transactions. Preserve byte forwarding, MMIO order,
   partial commits of faulting split stores, and reservation invalidations.
   Adjacent byte stores must remain distinguishable from a word store.
2. Prove a non-vacuous replacement for the witness. With disjoint code,
   a single aligned writer and no other overlapping writes, prove that all
   schedules returning an aligned load observe the old or new value. Exhibit
   both outcomes. Test W2, W4 and W8, overlapping accesses, DMA and LR/SC.
   Keep the old result as a historical test at the pre-fix revision.
3. Separately test an Sv39 walker racing a PTE replacement and a DMA write
   racing a split access. A single HBus list excludes interleavings. If the
   target includes them, give the affected operations resumable states or
   prove serialization under explicit software ownership assumptions.
4. Use [the direct-to-relaxed bridge](../../proofs/SailEquiv/Boundary/Relaxed/DirectRelaxedMacro.v)
   after rechecking the drain changes. For safety transfer from a proof on
   the handwritten machine to Sail, require inclusion of the in-scope Sail
   observations in the handwritten observations, including termination,
   exceptions, RAM and MMIO at the chosen boundaries. The reverse sequential
   direction is still required for the planned bisimulation. Neither direction
   alone proves coverage of concurrent hardware. For that, prove a separate
   inclusion from the target concurrent executions to the model, with the
   relevant platform, observations and environment assumptions.
