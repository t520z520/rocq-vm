# Comparing machine semantics with MachCSL

Audit of the 2026-12-12 working tree (base `4a3dc4a`) against the
[xv6iris Rocq snapshot](https://github.com/mit-pdos/xv6iris/tree/e2d23d627ae3e9c9520399121d260f11592df45f).
The [MachCSL paper](https://arxiv.org/abs/2609.04043) describes the design in §3.
The executable checks below distinguish a full rocq-vm system trace from a
small companion experiment on the xv6iris standalone memory model.

See [the three-step store audit](aligned-store.md) for the local trace.
The comparison below uses the Rocq snapshot. A separate Lean experiment at
the end examines device dispatch only.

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

## Reproduce the Rocq comparison

From the repository root in `nix develop`, use an xv6iris checkout
containing the pinned Rocq revision.

```sh
git clone --branch rocq --single-branch https://github.com/mit-pdos/xv6iris.git .build/xv6iris-rocq
tests/semantics/machcsl/check.sh .build/xv6iris-rocq
```

The script compiles TsoMem, TsoLitmus and
[LogAudit.v](../../tests/semantics/machcsl/LogAudit.v). For the single W4
message, views 0 and 1 return only the old or the complete new word. The
script reports assumptions for selected litmus outcomes. It does not build
the entire upstream machine.

## Separate Lean device experiment

[FabricAudit.lean](../../tests/semantics/machcsl/FabricAudit.lean) checks
[the Lean device fabric](https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/MachCSL/Dev/Fabric.lean).
It establishes that naturally aligned 1, 2, 4 and 8 byte transactions with
a decoded start address fit the selected window. The fabric alone accepts
a two-byte transaction at `0x100011ff`, the last byte of the virtio window.
This example is misaligned. Whether a CPU execution can issue such a request
requires a separate argument.

Run `tests/semantics/machcsl/check-fabric.sh PATH_TO_LEAN_CHECKOUT` with
Lean 4.34.1 on PATH or set `LEAN` to its absolute path. The script reads
the pinned revision using Git and uses only four declarations from TsoMem
alongside the device modules. Its result has that reduced scope.
