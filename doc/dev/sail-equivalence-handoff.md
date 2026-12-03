# Sail–RocqVM Equivalence: Multi-Agent Coordination & Handoff Runbook

This document is the **live operational entry point** for:
1. **Concurrent helper agents** working in parallel without file/build conflicts.
2. **Seamless takeover** if the primary agent hits quota/context limits.

Read [`sail-equivalence-plan.md`](sail-equivalence-plan.md) for invariants and target theorems, and [`sail-equivalence-status.md`](sail-equivalence-status.md) for the full module inventory.

---

## 1. Environment & Non-Conflict Rules (Read First!)

- **Repo**: `/root/rocq-vm`
- **Single-file compiler**: `(ulimit -v 3500000; timeout 90s /tmp/opencode/rocq.sh <file.v>)`
  - `.rocq.sh` sources `.direnv/flake-profile-a5d5b61aa8a61b7d9d765e1daf971a9a578f1cfa.rc` and runs `rocq c -Q src RocqVM -Q proofs RocqVMProofs`.
- **Hardware limits**: ~27 GiB RAM + 8 GiB swap, 12 cores.
  - Keep at most **2–3 concurrent `rocq c` processes** across all agents (each capped at `3.5 GB`).
  - **NEVER** run `make -f Makefile.proofs` concurrently or with `-j > 1`.

### File Ownership & Locking Rules (Prevent Collisions)
1. **Coordinator-only shared files** (helper agents must **NEVER** edit these unless explicitly acting as coordinator after a takeover):
   - `_CoqProject.proofs`
   - `Makefile.proofs`
   - `doc/dev/sail-equivalence-status.md`
   - `proofs/SailEquiv/HartStateEquiv.v`
   - `proofs/SailEquiv/StepEquiv.v`
   - `src/**` (must **never** be modified without explicit user approval, and must **never** import `Riscv.*`)
2. **Helper agents work only in their claimed new `.v` file(s)** listed in Section 4 (or a brand-new `proofs/SailEquiv/<Topic>.v` not yet in the repo).
3. **Scratch files**: Put all temporary probe scripts in `/tmp/opencode/` — **never** leave `_probe*`, `_scratch*`, or `ZScratch*` files inside `proofs/SailEquiv/`.
4. **Zero-admit rule**: No `Admitted`, `admit`, custom `Axiom`, `Parameter`, or `Set Default Timeout` in any deliverable.

---

## 2. Proven Tactic Patterns (Avoid Known OOM/Timeout Traps)

1. **`Sail.currentlyEnabled` reads `misa`**:
   - `currentlyEnabled Ext_Zca` and `currentlyEnabled Ext_M` actually read `ST.misa` in this export. Never rewrite them to `ST.returnM true`; use `sail_run` with a `misa` bit hypothesis (see `JumpAlignment.v` and `MulEquiv_DecodeFull.v`).
   - Disabled extensions (`Ext_Sdtrig`, `Ext_Zicfilp`, `Ext_Ssdbltrp`, `Ext_H`, `Ext_Zicbop`, `Ext_Zicond`) reduce to `ST.returnM false`.
2. **Deep `Sail.ext_decode` (`encdec_backwards`, ~200+ arms)**:
   - **DO NOT** peel arms with `do N (peel_false_guard ...)` over the full `encdec_backwards` term — it blows past `3.5 GB` RAM around arm 35.
   - **USE** the prefix-extraction pattern in `proofs/SailEquiv/MulEquiv_DecodeFull.v`: extract only the target arms into a helper `m_ext_arms w tail` and prove `encdec_backwards_m_prefix` once by peeling only preceding arms with `skip_arm` / `let_head_eq` without unfolding `tail`.
3. **Large monadic dispatchers (`Sail.doCSR`, `Sail.execute`)**:
   - **DO NOT** unfold `doCSR` globally at once.
   - **USE** the factored `sail_run_bind` pattern in `proofs/SailEquiv/CsrEquiv_PlainRw.v` and `CsrBodyMcountinhibit.v`: prove `check_CSR_result`, `read_CSR`, `write_CSR`, `rX_bits`, `wX_bits` separately, then compose via `sail_run_bind`.
4. **Register frame & `vm_compute` hygiene**:
   - Never run `vm_compute` on symbolic `ST.regstate` or RAM maps. Evaluate small ground projections first, then lift via `run_sail_sound` and `sail_run_deterministic`, or `register_lookup_set_other by reflexivity`.

---

## 3. Current Progress Snapshot (~60%–65%)

- **All files in `_CoqProject.proofs` compile cleanly** via serial `make -f Makefile.proofs -j1`.
- **Completed major milestones**:
  - Full `R_hart` (`HartStateEquiv.v`) + Bare `StepEquiv.v` (`opimm`, `op`, `opw`, `shiftimm`, `shiftimm32`, `addiw`, `upper`, `branch`, `jal`, `jalr`, `load`, `store`, `mti`).
  - RV64I & RVC (`PC = 0 mod 4` and `PC = 2 mod 4` under `misa.C`).
  - RV64M: all 13 op bodies + symbolic `ext_decode` (`MulEquiv_DecodeFull.v`) + `MUL`/`MULW` full Bare macros (`MulEquiv_FullComposition.v`).
  - RV64F/D: `FADD`/`FSUB`/`FMUL`/`FDIV`/`FSQRT`/`FMIN`/`FMAX` (`S`/`D`) + `R_fcsr_accrue_bridge_holds` (`FloatEquiv_{Freg,Dirty,Rel,Op,Unary,MinMax}.v`).
  - CSR: `mcountinhibit` full macros + `mscratch` `doCSR` (`CsrEquiv_PlainRw.v`).
  - Sv39: PTE validity (`pte_is_invalid` full run), superpage alignment, `tlb_get_ppn` address composition, `pt_walk` step classification (`Sv39EquivPtw.v`).
  - PMP: all-OFF, entry 0 TOR complete, entry 0 OFF + entry 1 TOR (`PmpEquivTorComplete.v`, `PmpEquivTorIndexed.v`).
  - IRQ / Trap / WFI: MTI full `trap_handler_inner` run (`TrapEquivMtiRun.v`) + `paired_mti_macro` without inner-handler premise (`IrqEquivMtiComposition.v`) + WFI wait/wake.
  - AMO: 9 Zaamo ops + sequential RAM `BusAMO` + effect adapter (`AmoEquivRam.v`, `AmoEquivEffects.v`).

---

## 4. Live Work Queue (Claim Before Starting!)

Before starting a task, a helper agent (or coordinator) should edit its status row here from `READY` to `CLAIMED (<agent-id>, <ISO-time>)` and set it to `COMPILED` (waiting for coordinator merge into `_CoqProject.proofs`) once `rocq.sh` passes with zero admits/axioms.

| ID | Target File(s) | Scope & Goal | Key References | Status |
|---|---|---|---|---|
| `Q1` | `proofs/SailEquiv/MulEquiv_DivComposition.v` | Compose full Bare quiescent macros for `DIV`/`DIVU`/`REM`/`REMU`/`DIVW`/`DIVUW`/`REMW`/`REMUW` (`div_bare_step`, `divw_bare_step`) from `R_bare_boundary` | `MulEquiv_DivMacro.v`, `MulEquiv_DecodeFull.v`, `MulEquiv_FullComposition.v`, `StepEquiv.v` | `READY` |
| `Q2` | `proofs/SailEquiv/FloatEquiv_Sgnj.v` | Instruction-body equivalence for `FSGNJ`/`FSGNJN`/`FSGNJX` (`S`/`D`) and/or `FCVT`/`FCMP`/`FCLASS` | `FloatEquiv_Op.v`, `FloatEquiv_Unary.v`, `src/ISA/Hart.v` | `READY` |
| `Q3` | `proofs/SailEquiv/FloatEquiv_Fma.v` | Instruction-body equivalence for `FMADD`/`FMSUB`/`FNMSUB`/`FNMADD` (`S`/`D`) | `FloatEquiv_Op.v`, `SailBridge.v` | `READY` |
| `Q4` | `proofs/SailEquiv/CsrEquiv_SupervisorRw.v` | `read_CSR`, `write_CSR`, factored `doCSR` for `sscratch` (`0x140`), `sepc` (`0x141`), `scause` (`0x142`), `stval` (`0x143`) | `CsrEquiv_PlainRw.v`, `HartStateEquiv.v` | `READY` |
| `Q5` | `proofs/SailEquiv/CsrEquiv_Mstatus.v` | `read_CSR` / `write_CSR` / `doCSR` equivalence for `mstatus` (`0x300`) and `sstatus` (`0x100`) masked view | `CsrEquiv_PlainRw.v`, `src/ISA/CSR.v` | `READY` |
| `Q6` | `proofs/SailEquiv/BExtEquiv_Op.v` | Execution-body equivalence for `Zba`/`Zbb`/`Zbs` instructions (`ADDUW`, `SH1ADD`, `CLZ`, `ANDN`, `BSET`, etc.) | `ExecEquiv_Op.v`, `src/ISA/IntArith.v` | `READY` |
| `Q7` | `proofs/SailEquiv/Sv39EquivWalkRun.v` | Full recursive `Sail.sv39_ptw` / `pt_walk` run against `Sv39.sv39_ptw` with plain RAM reads | `Sv39EquivPtw.v`, `Sv39EquivAddress.v`, `RamReadAdapter.v` | `READY` |
| `Q8` | `proofs/SailEquiv/MemMisalignedMacro.v` | Compose full `checked_mem_read` loop and misaligned halfword macro | `MemMisaligned.v`, `MemMisalignedChecked.v` | `READY` |
| `Q9` | `proofs/SailEquiv/PrivEquiv_MretSret.v` | `MRET` / `SRET` execution-body equivalence + `R_hart` CSR/PC/priv updates | `TrapEquivProjection.v`, `HartStateEquiv.v` | `READY` |
| `Q10` | `proofs/SailEquiv/StepEquiv_RHartPres.v` | Upgrade Bare step corollaries from `(R_pc /\ R_xregs /\ R_counters)` to full `R_hart h' s'` preservation | `HartStateEquiv.v`, `StepEquiv.v` | `READY` |

---

## 5. Coordinator Takeover Checklist (After Interruption)

If taking over after the previous coordinator stopped or hit quota:
1. Check `ps aux | grep -E "rocqworker|opencode"` and terminate any orphaned `rocqworker` from canceled runs.
2. Run `git status --short` in `/root/rocq-vm` to see any `COMPILED` `.v` files not yet in `_CoqProject.proofs`.
3. Verify each candidate `.v` file has no `Admitted`/`admit`/`Axiom` and passes `(ulimit -v 3500000; timeout 90s /tmp/opencode/rocq.sh <file.v>)`.
4. Add verified files in dependency order to `_CoqProject.proofs`, update `doc/dev/sail-equivalence-status.md` and Section 4 above, then run:
   ```sh
   source .direnv/flake-profile-a5d5b61aa8a61b7d9d765e1daf971a9a578f1cfa.rc >/dev/null 2>&1
   rocq makefile -f _CoqProject $(cat _CoqProject.proofs) -o Makefile.proofs
   make -f Makefile.proofs -j1
   ```
