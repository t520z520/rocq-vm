# Developer & AI Agent Implementation Guide

> **Status**: Living engineering handbook for human contributors and AI agents (including subagents) working on `src/`, `runner/`, `tests/`, and `proofs/`.

---

## 1. Environment & Toolchain (`flake.nix`)

Enter the development shell via `nix develop` (or direnv `.envrc`):

- **Rocq 9.1.1**: `rocq-core`, `stdlib`, `stdpp 1.13`, `flocq 4.2.2`, `vsrocq-language-server`.
- **Golden Sail Model**: `rocq-sail-stdpp` and compiled `Riscv` (`rva20s64_types`, `rva20s64`).
- **Runner & Smoke Test Toolchain**: `ocaml` (`ocamlopt`), `riscv64-none-elf-gcc` / `objcopy`, and pinned upstream `riscv-tests` exposed at `$RISCV_TESTS_SRC`.

---

## 2. Core Coding Conventions

1. **Bitvectors**: Use `stdpp.bitvector.bv` uniformly across `src/`. Do **not** introduce `bbv`, `coqutil.Word`, or custom bitvector types—`SailStdpp` is built on `stdpp`, keeping Sail equivalence proofs low-friction.
2. **Pure helpers vs. Inductive relations**:
   - Keep decoding, RVC decompression, RV64I/M arithmetic, Flocq FP kernels, 16-entry PMP matching, and CSR masking as **pure `Definition`/`Fixpoint` functions**.
   - Keep `Inductive hart_step` (family-grouped) and `Inductive sys_step` shallow so `inversion` never explodes.
3. **No dependency on generated Sail code in `src/`**: Modules under `src/` must **never** `Require Import Riscv.*`. Only `proofs/SailEquiv/` imports `Riscv.rva20s64_types` and `Riscv.rva20s64`.
4. **Parameterize FP kernels via `Class FloatOps`**: Never hardcode Flocq calls directly inside `Hart.v`. Route all raw IEEE-754 scalar ops through `FloatOps` so `Hart.v` works with both `FlocqFloatOps` (production) and Sail's `Axiom riscv_f32*/f64*` (equivalence proofs).
5. **Byte-granular memory & Store Buffer**: RAM and `Ztso` Store Buffer forwarding operate at byte granularity to handle `Zicclsm` misaligned accesses cleanly.
6. **Single Source of Truth**: Never duplicate derived CSR views (`sstatus`, `sie`, `sip`, `frm`, `fflags`) or external interrupt pins (`MEIP/SEIP/MTIP/MSIP`) as mutable fields in `HartState`.

---

## 3. `config/rva20s64.json` Alignment Checklist

All constants and edge-case rules in `src/ISA/` match `config/rva20s64.json` verbatim:

- `xlen = 64`, `physaddr_bits = 56`, `asidlen = 16`, `privileged_isa_version = Privileged_ISA_1_12`
- `pmp`: `count = 16`, `usable_count = 16`, `grain = 0`, TOR/NA4/NAPOT supported, `pmpcfg_write_only = PMP_ClearPermissions`
- `misaligned`: `load_store = None` (split in increasing address order, `default_allowed_within_exp = 0`, `byte_by_byte = false`); `amo = Some AccessFault`, `lrsc = Some AccessFault`
- `fflags_dirty_policy = Fflags_Dirty_Precise`; `mstatus.fs_legal_states = ExtContext_FourState`, `vs_legal_states = ExtContext_Off`
- `medeleg = 0xB3FF`, `mideleg = 0x2222`, `mcounteren/scounteren = 0x7`, `mcountinhibit = 0xFFFF_FFFD`
- `mtvec`/`stvec`: Direct & Vectored supported (4-byte aligned); `xtvec_mode = Xtvec_Ignore`
- `Svade = true`, `Svadu = false`; `Sstc = true` (`stimecmp` `0x14D`, `menvcfg.STCE`); `B = true` (`Zba`, `Zbb`, `Zbs`); `reservation_set_size_exp = 3` (8 bytes), `invalidate_on_same_hart_store = false`, `invalidate_on_xret = false`

---

## 4. Current Repository Layout

```text
rocq-vm/
├── src/
│   ├── Base/        (Types.v, BitOps.v, Platform.v)
│   ├── ISA/         (Ast.v, Decode.v, IntArith.v, FloatOps.v, FloatFlocq.v,
│   │                 PMP.v, CSR.v, Sv39.v, Hart.v)
│   ├── Bus/         (Interface.v, RAM.v, CLINT.v, PLIC.v, UART.v, VirtioBlk.v)
│   ├── Machine/     (Virt.v)
│   └── Exec/        (Runner.v, Extract.v)
├── runner/
│   └── main.ml      (OCaml CLI shell executing extracted rocq_vm.ml)
├── tests/
│   ├── uart-env/    (riscv_test.h, link.ld — UART0 PASS/FAIL, NO HTIF)
│   └── run_smoke.sh (Compiles & runs upstream riscv-tests over UART0)
└── proofs/          (Planned: Invariants/ and SailEquiv/)
```

---

## 5. Building the Runner & Running UART Smoke Verification

Inside `nix develop`:

```bash
# 1. Re-extract OCaml code after editing src/
rocq c -Q src RocqVM src/Exec/Runner.v
rocq c -Q src RocqVM src/Exec/Extract.v

# 2. Compile native OCaml runner shell
ocamlopt -O2 -I runner/extracted \
  runner/extracted/rocq_vm.mli runner/extracted/rocq_vm.ml \
  runner/main.ml -o runner/rocq-vm-run

# 3. Run upstream riscv-tests smoke suite over NS16550A UART0 (zero HTIF)
./tests/run_smoke.sh
```

---

## 6. Milestone Status

- **M1 — Core Framework & Integer Hart** — **Done** (`src/Base/*`, `src/Bus/Interface.v`, `src/ISA/Ast.v`, `Decode.v`, `IntArith.v`, `Hart.v`)
- **M2 — Complete Flocq IEEE-754 F/D** — **Done** (`src/ISA/FloatOps.v`, `FloatFlocq.v`, zero custom axioms)
- **M3 — Full Privilege Architecture** — **Done** (`src/ISA/PMP.v`, `CSR.v`, `Sv39.v`, `Hart.v`)
- **M4 — `virt` Whole-Machine Composition & UART Suites** — **Done** (`src/Bus/*`, `src/Machine/Virt.v`, `src/Exec/*`, `runner/` — 27/27 `riscv-tests`, 362/362 `riscv-arch-test` across `I/M/A/F/D/C/Zba/Zbb/Zbs`, OpenSBI v1.8 boot)
- **M5 — Golden-Model Hart Equivalence (`proofs/SailEquiv/`)** — **Next** (see [`sail-equivalence-plan.md`](./sail-equivalence-plan.md))
