# Developer & AI Agent Implementation Guide

> **Status**: Development plan & engineering handbook. Intended for human contributors and AI agents (including subagents) implementing `src/` and `proofs/`.

---

## 1. Environment & Dependency Setup

The repository is managed with Nix Flakes (`flake.nix`) targeting **Rocq 9.1**:

- **Already available in `devShell`**: `rocq-core`, `stdlib`, `stdpp`, `vsrocq-language-server`, `rocq-sail-stdpp`, and compiled `Riscv` (`rva20s64_types`, `rva20s64`).
- **Required addition for M2**: Add `rocqPkgs.flocq` to `flake.nix` (`devShells` and build derivations) for the complete IEEE-754 floating-point instance (`src/ISA/FloatFlocq.v`).
- **Build check**: Always verify compilation inside `nix develop` using `rocq c` / `rocq makefile` with `_CoqProject`.

---

## 2. Core Coding Conventions (Read Before Writing Any `.v` File)

1. **Bitvectors**: Use `stdpp.bitvector.bv` uniformly across `src/`. Do **not** introduce `bbv`, `coqutil.Word`, or custom bitvector types—`SailStdpp` is built on `stdpp`, so using `stdpp.bitvector.bv` keeps future Sail equivalence proofs nearly zero-cost.
2. **Pure helpers vs. Inductive relations**:
   - Write decoding, RVC decompression, RV64I/M arithmetic, Flocq FP kernels, 16-entry PMP matching, and CSR masking as **pure `Definition`/`Fixpoint` functions**.
   - Keep `Inductive hart_step` (~25–30 constructors grouped by instruction family) and `Inductive sys_step` small and shallow so `inversion` never explodes.
3. **No dependency on generated Sail code in `src/`**: Modules under `src/` must **never** `Require Import Riscv.*`. Only `proofs/SailEquiv/` imports `Riscv.rva20s64_types` and `Riscv.rva20s64`.
4. **Parameterize FP kernels via `Class FloatOps`**: Never hardcode Flocq calls directly inside `Hart.v`. Route all raw IEEE-754 scalar ops through `FloatOps` so `Hart.v` works seamlessly with both `FloatFlocq.v` (production) and Sail's `Axiom riscv_f32*/f64*` (equivalence proofs).
5. **Byte-granular memory & Store Buffer**: Implement RAM reads/writes and `Ztso` Store Buffer forwarding at byte granularity from day 1 to handle `Zicclsm` misaligned accesses cleanly.
6. **Single Source of Truth**: Never store derived views (`sstatus`, `sie`, `sip`, `frm`, `fflags`) or external interrupt pins (`MEIP/SEIP/MTIP/MSIP`) as mutable fields in `HartState`.

---

## 3. `config/rva20s64.json` Alignment Checklist

When implementing `src/ISA/`, every constant and edge-case rule below **must** match `config/rva20s64.json` verbatim:

- `xlen = 64`, `physaddr_bits = 56`, `asidlen = 16`, `privileged_isa_version = Privileged_ISA_1_12`
- `pmp`: `count = 16`, `usable_count = 16`, `grain = 0`, TOR/NA4/NAPOT supported, `pmpcfg_write_only = PMP_ClearPermissions`
- `misaligned`:
  - `load_store = None` (no misaligned exception; split in increasing address order, `default_allowed_within_exp = 0`, `byte_by_byte = false`)
  - `amo = Some AccessFault`, `lrsc = Some AccessFault`
- `fflags_dirty_policy = Fflags_Dirty_Precise`; `mstatus.fs_legal_states = ExtContext_FourState`, `vs_legal_states = ExtContext_Off`
- `medeleg.delegatable_bits = 0x0000_0000_0000_B3FF`
- `mideleg.delegatable_bits = 0x0000_0000_0000_2222`
- `mcounteren_writable_bits = 0x7`, `scounteren_writable_bits = 0x7`, `mcountinhibit.writable_bits = 0xFFFF_FFFD`
- `mtvec`/`stvec`: Direct & Vectored supported (4-byte aligned); `reserved_behavior.xtvec_mode = Xtvec_Ignore`
- `Svade = true`, `Svadu = false` (no hardware PTE A/D updates)
- `xtval_nonzero`: all standard faults write faulting VA / instruction bits
- `reservation`: `reservation_set_size_exp = 3` (8 bytes), `require_exact_reservation_addr = false`, `invalidate_on_same_hart_store = false`, `invalidate_on_xret = false`

---

## 4. Planned Directory Layout

```text
rocq-vm/
├── src/
│   ├── Base/
│   │   ├── Types.v              # paddr, vaddr, reg_id, PrivilegeMode, AccessWidth
│   │   ├── BitOps.v             # bv slicing, sign/zero extension helpers
│   │   └── Platform.v           # PlatformConfig, PMA attributes, address lookup
│   ├── ISA/
│   │   ├── Ast.v                # Family-grouped instruction AST
│   │   ├── Decode.v             # 32-bit decode & 16-bit RVC decompression
│   │   ├── IntArith.v           # RV64I / M pure arithmetic
│   │   ├── FloatOps.v           # Parameterized IEEE-754 kernel typeclass
│   │   ├── FloatFlocq.v         # Complete axiom-free Flocq F/D instance
│   │   ├── CSR.v                # CSR views, masks, permissions, and traps
│   │   ├── PMP.v                # 16-entry PMP (TOR/NA4/NAPOT)
│   │   ├── Sv39.v               # Sv39 PTW & non-deterministic abstract TLB
│   │   └── Hart.v               # HartState, Ztso Store Buffer, I-Cache, hart_step
│   ├── Bus/
│   │   ├── Interface.v          # Unified relational BusReq/BusResp & RAM axioms
│   │   ├── RAM.v                # Physical RAM + Boot ROM/DTB
│   │   ├── CLINT.v              # Machine timer & software interrupts
│   │   ├── PLIC.v               # Platform-level external interrupt controller
│   │   ├── UART.v               # NS16550A serial console
│   │   └── VirtioBlk.v          # virtio-blk MMIO slave + DMA master
│   └── Machine/
│       └── Virt.v               # SysState Cartesian product, wiring, sys_step
└── proofs/
    ├── Invariants/              # RAM frame condition, CSR view consistency, etc.
    └── SailEquiv/               # See dev/sail-equivalence-plan.md
```

---

## 5. Phased Milestones & Acceptance Criteria

Work proceeds **hart-first** (M1–M4), then **whole-machine peripherals** (M5):

1. **M1 — Core Framework & Integer Hart (~1,500 LOC)**
   - Implement `Base/`, `Bus/Interface.v`, `Bus/RAM.v` (with read purity + frame condition), `Ast.v`, `Decode.v` (RV64IMAC), `IntArith.v`, and initial `Hart.v` (with byte-granular `Ztso` Store Buffer and abstract I-Cache).
   - *Acceptance*: Compiles cleanly with `rocq c`; RAM frame condition and basic instruction execution sanity lemmas proved.
2. **M2 — Complete IEEE-754 Floating-Point (~1,800 LOC)**
   - Add `Flocq` to `flake.nix`; implement `FloatOps.v` and `FloatFlocq.v` (all F/D ops, NaN-boxing, FMA, `fsqrt`, `fmin`/`fmax`, conversions, `fclass`, `Fflags_Dirty_Precise`).
   - *Acceptance*: Zero axioms in `src/ISA/FloatFlocq.v`; FP instruction families integrated into `Hart.v`.
3. **M3 — Full Privilege Architecture (~1,800 LOC)**
   - Implement `CSR.v`, `PMP.v` (16 entries), `Sv39.v` (3-level PTW + abstract TLB + `SFENCE.VMA`), trap delegation/priorities, `mret`/`sret`/`wfi`.
   - *Acceptance*: Complete single-hart RVA20S64 + Ztso `hart_step` compiles cleanly with all `config/rva20s64.json` rules enforced.
4. **M4 — Golden-Model Hart Equivalence (`proofs/SailEquiv/`)**
   - Execute the proof plan in [`sail-equivalence-plan.md`](./sail-equivalence-plan.md) for `hart_step` vs. `Riscv.rva20s64.try_step`.
   - *Acceptance*: Per-family simulation lemmas and top-level sequential bisimulation + relaxed inclusion theorems compile with zero added axioms.
5. **M5 — `virt` Whole-Machine Composition (~1,200 LOC)**
   - Implement `CLINT.v`, `PLIC.v`, `UART.v`, `VirtioBlk.v` (MMIO + symmetric DMA), and `Machine/Virt.v` (`IrqLines` wiring + `LR/SC` bus snooping + `sys_step`).
   - *Acceptance*: Whole-machine model compiles cleanly; device frame/isolation invariants proved.
