# Rocq API reference

This guide covers the main entry points for proofs using the handwritten model. The definitions and their premises in source are authoritative; this page is an orientation, not a completeness or correctness theorem. Compile downstream files with the project’s Rocq version and load path from [`_CoqProject`](../../_CoqProject).

## Modules

The logical namespace is `RocqVM` (`-Q src RocqVM`). For single-hart instruction semantics, the usual imports are:

```coq
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast Decode IntArith FloatOps FloatFlocq PMP CSR Sv39 Hart.
```

For the composed QEMU-virt-style board, import the machine and device modules:

```coq
From RocqVM.Bus Require Import RAM CLINT PLIC UART VirtioBlk.
From RocqVM.Machine Require Import Virt.
```

The `FloatOps` typeclass is a parameter of hart and machine semantics. Importing `FloatFlocq` makes its `FlocqFloatOps` global instance available for the production handwritten model. The Sail comparison path uses a separate instance; its assumptions and checked scope are recorded in the [equivalence status](../dev/sail-equivalence-status.md).

## Single-hart relations

The main relation has the form `hart_step cfg irqs mtime h event h'`.

`cfg` is a `PlatformConfig`, `irqs` is the current `IrqLines`, and `mtime` is the timer value supplied to the step. The result state `h'` is related to `h` by one hart transition. `event` is `HInternal` for a transition with no bus list or `HBus txns` for a transition that emits bus transactions. The list is part of the relation; it records requests and their responses in order.

`HartState` is defined in [`Hart.v`](../../src/ISA/Hart.v); CSRs are grouped in `hart_csr : CsrState`. Prefer the provided accessors such as `read_xreg`, `write_xreg`, `read_freg`, and CSR functions over manually duplicating derived views. In particular, x0 reads as zero and writes have no effect through the integer-register accessors.

`hart_step` erases architectural outcome labels. If a theorem needs to distinguish retirement, traps, or WFI outcomes, use `hart_step_labeled`; its label is paired with the bus event and includes `HMicrostep`, `HRetired`, `HTrap`, `HWfiEntered`, `HWfiIdle`, and `HWfiWake`. This explicit evidence matters when counters are inhibited. `hart_step_direct` and `hart_step_direct_labeled` use the direct translation relation, which is useful in comparison code; ordinary machine execution selects its translation relation from board configuration.

Minimal elaboration check:

```coq
From RocqVM.ISA Require Import FloatFlocq Hart.
Check (@hart_step FlocqFloatOps).
Check (@hart_step_labeled FlocqFloatOps).
```

For a concrete transition proof, unfold or apply the constructor whose premises match the current instruction and environment. For example, an instruction step generally requires fetch/decode evidence and, for memory operations, the relevant translation, PMA/PMP, store-buffer, and bus response premises. A constructor name alone is not evidence that those premises hold.

## Whole-machine initialization and step

`VirtBoardConfig` drives the address map and each hart’s `PlatformConfig`. A small board setup can use the provided constructor and initializer:

```coq
From Stdlib Require Import ZArith List.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatFlocq.
From RocqVM.Machine Require Import Virt.
Import ListNotations.
Open Scope Z_scope.

Definition board : VirtBoardConfig := qemu_virt_config 1%nat (128 * 1048576).
Definition initial : SysState :=
  init_sys_state board (Z_to_bv 64 0x80000000)
    [] empty_ram ∅ 0.
```

The initializer places each hart in M mode at `entry_pc`, sets `a0` to its hart ID and `a1` to the board’s DTB address, initializes device states, loads the supplied DTB bytes into ROM, and uses the caller-supplied RAM and disk state. The example uses an empty DTB, empty RAM, and empty disk; it is a shape example, not a bootable image.

`sys_step board sys event sys'` composes a hart transition with the bus router, allows virtio-blk DMA on non-Sail boards, exposes UART input/output as events, and advances the CLINT timer. Its constructors are in [`Virt.v`](../../src/Machine/Virt.v). A hart’s `HBus txns` list is routed sequentially in one machine transition, so another hart or DMA master cannot interleave between members of that list. Separate `sys_step` transitions can interleave.

## Reusing RAM results

In [RAM.v](../../src/Bus/RAM.v), `ram_load_pure` gives equality of the
two RAM states after a successful load. For a successful store,
`ram_store_frame` gives equality of lookups outside the written interval
under the strict upper bound `address + width < 2^64`. For a whole-board
proof, first establish that the transaction went to RAM. A PLIC claim
read, for instance, can change device state.

For an example using only the public machine relation, see
[UartFrame.v](../../examples/UartFrame.v). The [hart](hart-isa.md) and
[board](machine-bus.md) guides explain how the observations differ.
