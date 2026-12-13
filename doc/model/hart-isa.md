# Single-hart ISA model

Start with [Hart.v](../../src/ISA/Hart.v) to see which transitions are
possible. A hart receives time and interrupt lines as inputs. A
[board](machine-bus.md) supplies those inputs and checks the bus responses
that the hart assumes.

## Target and configuration

| Layer | Choices |
| --- | --- |
| Instructions | RV64 integer, multiply/divide, atomics, F/D, compressed, Zba/Zbb/Zbs, CSR, counter and instruction-fence operations |
| Privilege and memory | M/S/U, Privileged ISA 1.12 target, Sstc, 16 PMP entries, Bare and Sv39 with Svade |
| Sail export | [Configuration](../../config/rocq-hart.json) with 56 physical address bits and 16 ASID bits |
| Board inputs | [PlatformConfig](../../src/Base/Platform.v) supplies PMAs, identifiers, reservation granule and WFI policy |

RVA20S64 and Ztso describe design targets. For the actual comparison
scope see [proof status](../dev/sail-equivalence-status.md). The store
publication rule below admits a behavior incompatible with aligned atomicity.

## State and observations

`HartState` contains the current privilege and PC, integer and floating-point register functions, a bundled `CsrState`, LR/SC reservation, WFI flag, store buffer, abstract TLB, and instruction cache. Use `read_xreg` and `write_xreg` to preserve x0 behavior. FPRs are raw 64-bit words; the FP instruction rules handle single-precision boxing. `write_freg` updates the FP register and marks FS dirty through `dirty_fs`.

Some CSR reads are views or combine state with inputs. For example, `get_sstatus` masks `mstatus`, `get_sie` masks `mie`, and `get_sip` combines software and interrupt state. Consult [`CSR.v`](../../src/ISA/CSR.v) for the read/write behavior before treating CSR storage as independent fields.

The public `hart_step` relation labels a transition with `HInternal` or `HBus txns`. This event is useful for composing the hart with a bus, but it does not say whether an instruction retired. The labeled relation `hart_step_labeled` additionally records `HMicrostep`, `HRetired`, `HTrap`, and WFI outcomes. Counter values are not a substitute for these labels: counter inhibition can suppress increments.

```coq
From RocqVM.ISA Require Import FloatFlocq Hart.
(* With the global FlocqFloatOps instance in scope: *)
Check hart_step.
Check hart_step_labeled.
```

## Memory and ordering model

Normal-memory stores are enqueued as byte entries in a FIFO store buffer. Loads forward the newest buffered value for each overlapping byte. A background drain exposes the head byte as a width-1 bus store. Consequently a multi-byte store can become visible in separate steps; this model permits tearing. A proof about atomic publication or indivisible multi-byte visibility cannot rely on the store buffer behaving atomically. See the [checked two-hart example](../validation/aligned-store.md).

MMIO accesses bypass the buffer. A hart transition exposes an ordered
list of bus transactions. The machine cannot interleave another master
within that list, but it can schedule a different hart between drains.

### What if an access crosses a page?

For an ordinary misaligned word at offset 1, `split_access_chunks`
selects W1, W2, W1 in ascending address order. The Sail scalar path
uses `scalar_virtual_ranges` to separate paged fragments before choosing
physical chunks. A fault on a later fragment need not undo the effects
of an earlier one. Distinguish such a split from the separate problem
of publishing a naturally aligned store one byte at a time.

### What changes at a fence?

| Operation | Preconditions and effects in the successful rule |
| --- | --- |
| `FENCE` | If the predecessor includes W and the successor includes R, W or O, the buffer must already be empty. |
| `FENCE.I` | Requires an empty buffer and clears this hart's instruction cache. |
| `SFENCE.VMA` | Checks privilege and TVM, requires an empty buffer and applies [the translation filter](../../src/ISA/Sv39.v) selected by the address and ASID operands. |

A drain is a separate step. A fence requiring an empty buffer cannot
itself publish the pending bytes. A refill can replace cached instruction
bytes, and a background step can evict an arbitrary subset. A proof about
code replacement must account for other harts retaining stale instructions
after the writer executes its own `FENCE.I`.

The relaxed translation relation allows matching cached translations or a
page-table walk. The Sail board selects the direct-mapped variant. A
[collision example](../../proofs/SailEquiv/Memory/Caches/TlbBoundaryPolicy.v) shows why
the two policies differ.

## Floating point

The hart stores raw 64-bit FPR values. This lets bitwise moves preserve
patterns and single-precision operations check NaN boxing. Instruction
rules also handle disabled FP state, rounding-mode selection and CSR updates.
[FloatOps](../../src/ISA/FloatOps.v) separates these rules from arithmetic.
Use [FlocqFloatOps](../../src/ISA/FloatFlocq.v) for concrete binary32 and
binary64 semantics. The [Sail comparison](../dev/sail-equivalence-plan.md)
uses the exported primitives instead.
