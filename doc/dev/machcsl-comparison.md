# What a sequential Sail match establishes about the concurrent machine

Audit of the 2026-12-12 working tree (base `4a3dc4a`) against the
[xv6iris Rocq snapshot](https://github.com/mit-pdos/xv6iris/tree/e2d23d627ae3e9c9520399121d260f11592df45f).
The [MachCSL paper](https://arxiv.org/abs/2609.04043) describes the design in §3.
The executable checks below distinguish a full rocq-vm system trace from a
small companion experiment on the xv6iris standalone memory model.

## Aligned stores can tear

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
step between drains. [RamDrain.v](../../proofs/SailEquiv/RamDrain.v) proves
equal final memory after the full drain. It makes no claim about intermediate
readers. Byte forwarding is compatible with atomic publication.

## Operational differences

| Feature | rocq-vm | MachCSL at the pinned revision |
|---|---|---|
| CPU | Handwritten inductive rules with a separate Sail correspondence project | Generated Sail monad, interpreted one node per machine step |
| RAM writes | FIFO entries per byte | One log message per successful RAM write event, holding its byte footprint |
| Reads | In-order execution with byte forwarding | One view per read, own writes visible, per-byte coherence and relaxed read-to-read order |
| Instruction fetch | Physical byte map. A bus refill replaces both bytes of the halfword. Eviction takes a subset. | An instruction view independent of data forwarding. Each fetch chooses a log prefix at or above its floor. |
| FENCE.I | Requires an empty buffer and clears the local cache | Advances the instruction floor past own stores and at least to the data floor |
| Page table walks | Svade, hardware A/D update disabled in the pinned config. A list of bus transactions executes in one machine transition. | Svadu supported. Walk reads can interleave with other harts and devices. |

Source anchors in xv6iris are
[RAM reads](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/iris/RiscvLang.v#L974-L1016),
[writes and fences](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/iris/RiscvLang.v#L1060-L1118),
[interleaving](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/iris/RiscvLang.v#L1604-L1624),
[the machine memory types](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/iris/TsoMemPa.v#L1-L20)
and [the Sail configuration](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/model-xv6iris/sail-config-rv64d.json#L894-L899).
Iris provides the proof logic over this machine.

**Instruction cache.** After a new halfword refill, an eviction alone
cannot expose the old halfword at that address. The local test proves
this for 0x3344 replacing zero. In the log experiment, a non-authoring
agent can read the new word at view 1 and the old word at view 0 while the
instruction floor stays zero. This compares local choices, without claiming
a full program-level separation theorem. Keep the non-coherent cache and
test code-page reuse before and after FENCE.I. Proving software correct for
the explicit cache does not automatically cover all history-based choices.

**Memory ordering.** The upstream [litmus suite](https://github.com/mit-pdos/xv6iris/blob/e2d23d627ae3e9c9520399121d260f11592df45f/iris/TsoLitmus.v#L1-L27)
permits unfenced MP and IRIW. For MP the writer stores x then y and the
reader sees y new then x old. [Ztso](https://docs.riscv.org/reference/isa/unpriv/ztso-st-ext.html)
orders these loads and stores. Do not copy the relaxed verdict into a
Ztso test. The upstream standalone model also explicitly omits dependency
tracking. Neither comparison establishes full RVWMO compliance.

## Reproduce

Run in the project Rocq environment from the repository root. Both scripts
build from source in disposable directories and leave project objects alone.

```sh
tests/semantics/check-aligned-store.sh
git clone --branch rocq --single-branch https://github.com/mit-pdos/xv6iris.git /tmp/xv6iris
tests/semantics/machcsl/check.sh /tmp/xv6iris
```

The first command succeeds when the counterexample still exists. It checks
the code image, the three-step witness and the cache lemma. The second
script reads the pinned Git objects, compiles TsoMem and TsoLitmus, and checks
[LogAudit.v](../../tests/semantics/machcsl/LogAudit.v). For the single W4
message, views 0 and 1 return only the old or the complete new word. The
script also reports assumptions for mp_allowed, mp_fence_forbidden and
iriw_allowed. These are small model checks. No full MachCSL build is required.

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
4. Use [the direct-to-relaxed bridge](../../proofs/SailEquiv/DirectRelaxedMacro.v)
   after rechecking the drain changes. For safety transfer from a proof on
   the handwritten machine to Sail, require inclusion of the in-scope Sail
   observations in the handwritten observations, including termination,
   exceptions, RAM and MMIO at the chosen boundaries. The reverse sequential
   direction is still required for the planned bisimulation. Neither direction
   alone proves coverage of concurrent hardware. For that, prove a separate
   inclusion from the target concurrent executions to the model, with the
   relevant platform, observations and environment assumptions.
