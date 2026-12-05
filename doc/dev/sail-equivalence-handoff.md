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
   - During this handoff only the coordinator starts builds. Keep at most **2 concurrent `rocq c` processes** (each capped at `3.5 GB`); pause single-file checks during the serial project build.
  - **NEVER** run `make -f Makefile.proofs` concurrently or with `-j > 1`.

### Source change authorization

On 2026-12-04 the user explicitly authorized changes to `src/` for the
current and subsequent Sail equivalence work. Record why each semantic
change is needed, the matching Runner change, and the checked results in
this runbook or the proof status document. Keep `src/` free of `Riscv.*`
imports. The zero-admit and coordinator-only build rules still apply.

### File Ownership & Locking Rules (Prevent Collisions)
1. **Parallel Main-Agent Sessions**: If two main-agent sessions run concurrently:
   - Each session **MUST** claim a `READY` row in Section 4 (`CLAIMED (<session-id>, <ISO-time>)`) before creating/editing its `.v` file, editing **only** its own row in Section 4.
   - Each session **MUST** run at most **1–2 `rocq c` processes** (each capped at `ulimit -v 3500000; timeout 90s /tmp/opencode/rocq.sh <file.v>`).
   - **Do NOT** edit `_CoqProject.proofs`, `Makefile.proofs`, or run `make -f Makefile.proofs -j1` while another session is actively compiling; mark finished rows `COMPILED` in Section 4 and integrate serially when idle.
2. **Coordinator-only shared files** (helper subagents must **NEVER** edit these):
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

## 3. Current Progress Snapshot

- The serial build passed with 281 registered proof sources. This
  includes the selected Sail-board scalar range policy, the cross-page
  store that updates the next PTE, ordered PMA selection, the scalar PMP
  scan with per-entry correspondence supplied, and typed RAM effects.

- The full serial build passed with 270 registered proof sources. This
  includes the selected Sail direct-map TLB, its exact slot and fetch
  proofs, the labelled macro adapters, the actual reset fixture, the
  interrupt bit and privilege bridges, and the checked scalar RAM-edge
  discrepancy awaiting its separate source repair.

- The full serial build passed with 252 registered proof sources. It
  checks the selected Sail signal-generator board, the STCE transition,
  the LR.W/SC.W sequence with a subsequent unreserved SC, and typed
  Sail outcome extraction.
- The full serial build passed with 240 registered proof sources and the
  regenerated Sail reservation model. It includes the cross-page fetch
  fault fixture, slot-to-set projection for the two fetch halves, exact
  MTI macro pairing, and compressed breakpoint fixtures at both halfword
  alignments. The earlier 230-file checkpoint used the old generated
  reservation API.
- **Completed major milestones**:
  - Full `R_hart` (`HartStateEquiv.v`) + Bare `StepEquiv.v` (`opimm`, `op`, `opw`, `shiftimm`, `shiftimm32`, `addiw`, `upper`, `branch`, `jal`, `jalr`, `load`, `store`, `mti`).
  - RV64I & RVC (`PC = 0 mod 4` and `PC = 2 mod 4` under `misa.C`).
  - RV64M: all 13 op bodies + symbolic `ext_decode` + Bare multiplication and division/remainder macros (`MulEquiv_{DecodeFull,FullComposition,DivComposition}.v`).
  - RV64F/D: `FADD`/`FSUB`/`FMUL`/`FDIV`/`FSQRT`/`FMIN`/`FMAX`, sign injection, 4 FMA forms, `FEQ`/`FLT`/`FLE`/`FCLASS`, and all 18 `FCVT` conversions (`FloatEquiv_{Freg,Dirty,Rel,Op,Unary,MinMax,Sgnj,Fma,CmpClass,Cvt}.v`).
  - B-ext (`Zba`/`Zbs`/`Zbb`): `Zba` full, `Zbs` reg + imm (`BExtEquiv_Zbs.v`), `Zbb` reg/word/ext/rotate-imm and unary execution bodies (`BExtEquiv_Op.v`, `BExtEquiv_Zbb.v`, `BExtEquiv_ZbbUnary.v`).
  - CSR: `mcountinhibit` full macros, `mscratch`, `mstatus`/`sstatus` masked view (`CsrEquiv_Mstatus.v`), and machine-mode `sscratch`/`stval`/`sepc`/`scause` (`CsrEquiv_SupervisorRw.v`, `CsrEquiv_StvalWrite.v`, `CsrEquiv_SepcScause.v`).
  - Sv39: PTE validity (`pte_is_invalid`), superpage alignment, `tlb_get_ppn`, `pt_walk` step classification (`Sv39EquivPtw.v`), checked W8 `read_pte` + S-stage PTE address + `sail_ptw_trace_agrees` (`Sv39EquivWalkRun.v`).
  - Misaligned memory: `checked_mem_read` loop and misaligned halfword macro (`MemMisalignedMacro.v`).
  - PMP: all four address modes at all 16 entries for supervisor W8 PTE reads, including mixed and overlapping entries (`Sv39EquivPmpScan.v`).
  - IRQ / Trap / WFI / Fence: MTI full `trap_handler_inner` + `paired_mti_macro`, `MRET`/`SRET` full fetch-to-tick Bare macros (`PrivEquiv_MretSretMacro.v`), `FENCE`/`FENCE.I`/`SFENCE.VMA` (`FenceEquiv.v`), and WFI wait/wake.
  - AMO / LR-SC: 9 Zaamo ops + sequential RAM `BusAMO` (`AmoEquivRam.v`, `AmoEquivEffects.v`) + `Zalrsc` `LR`/`SC` reservation & RAM equivalence (`LrScEquiv.v`).

---

On baseline `698ba9a`, `WfiEquiv_MacroMismatch.v` checked the obstruction
in both directions with fixed RAM adapters. At the same clean related boot
boundary Sail waited with PC `0x80000000` and every valid RocqVM macro
advanced PC to `0x80000004`. The witness held for either `exit_wait`
argument and any Sail tick policy.

The WFI source repair keeps PC and `minstret` at entry and during a
waiting cycle. A wake retires the instruction and commits PC + 4. The
optional scheduler request checks TW when no enabled interrupt wakes the
hart. Interrupt arbitration resumes once the hart is active. `Runner.v`
uses the same WFI state updates and keeps its default wait policy.
`MacroSchedule.v` supplies the same forced-exit input to both models.
The obsolete mismatch module is excluded from the repaired proof build.
The source targets, WFI primitive modules, MTI composition, symbolic WFI
entry macro and concrete RAM regression passed. The full serial rebuild
of 213 proof files passed on 2026-12-05.

## 4. Live Work Queue (Claim Before Starting!)

Before starting a task, the coordinator sets its status from `READY` to `CLAIMED (<agent-id>, <ISO-time>)`. After a successful single-file check with no admits or new axioms, mark it `COMPILED`; mark it `INTEGRATED` after registering it in `_CoqProject.proofs`.

| ID | Target File(s) | Scope & Goal | Key References | Status |
|---|---|---|---|---|
| `Q1` | `proofs/SailEquiv/MulEquiv_DivComposition.v` | Compose full Bare quiescent macros for `DIV`/`DIVU`/`REM`/`REMU`/`DIVW`/`DIVUW`/`REMW`/`REMUW` (`div_bare_step`, `divw_bare_step`) from `R_bare_boundary` | `MulEquiv_DivMacro.v`, `MulEquiv_DecodeFull.v`, `MulEquiv_FullComposition.v`, `StepEquiv.v` | `INTEGRATED` |
| `Q2` | `proofs/SailEquiv/FloatEquiv_Sgnj.v` | Instruction-body equivalence for `FSGNJ`/`FSGNJN`/`FSGNJX` (`S`/`D`); `FCVT`/`FCMP`/`FCLASS` are separate follow-ups | `FloatEquiv_Op.v`, `FloatEquiv_Unary.v`, `src/ISA/Hart.v` | `INTEGRATED` |
| `Q3` | `proofs/SailEquiv/FloatEquiv_Fma.v` | Instruction-body equivalence for `FMADD`/`FMSUB`/`FNMSUB`/`FNMADD` (`S`/`D`), given matching rounding-mode selection | `FloatEquiv_Op.v`, `SailBridge.v` | `INTEGRATED` |
| `Q4` | `proofs/SailEquiv/CsrEquiv_SupervisorRw.v` | Machine-mode `read_CSR`, `write_CSR`, factored Sail `doCSR` for `sscratch` (`0x140`) and `stval` (`0x143`); `sepc`, `scause`, and full paired `doCSR` agreement remain open | `CsrEquiv_PlainRw.v`, `HartStateEquiv.v` | `INTEGRATED (partial supervisor CSR coverage)` |
| `Q5` | `proofs/SailEquiv/CsrEquiv_Mstatus.v` | `read_CSR` / `write_CSR` / `doCSR` equivalence for `mstatus` (`0x300`) and `sstatus` (`0x100`) masked view | `CsrEquiv_PlainRw.v`, `src/ISA/CSR.v` | `INTEGRATED` |
| `Q6` | `proofs/SailEquiv/BExtEquiv_Op.v` | Execution-body equivalence for the `Zbb` register forms `ANDN`/`ORN`/`XNOR` and the `Zbs` register form `BSET`; other B instructions remain open | `ExecEquiv_Op.v`, `src/ISA/IntArith.v` | `INTEGRATED (partial B coverage)` |
| `Q7` | `proofs/SailEquiv/Sv39EquivWalkRun.v` | Checked W8 `read_pte`, per-level S-stage PTE address agreement, pure `translate_PTE_addr`, and `sail_ptw_trace_agrees` interface for `Sail.pt_walk` vs `Sv39.sv39_ptw` | `Sv39EquivPtw.v`, `Sv39EquivAddress.v`, `RamReadAdapter.v` | `INTEGRATED` |
| `Q8` | `proofs/SailEquiv/MemMisalignedMacro.v` | Compose full `checked_mem_read` loop and misaligned halfword macro | `MemMisaligned.v`, `MemMisalignedChecked.v` | `INTEGRATED` |
| `Q9` | `proofs/SailEquiv/PrivEquiv_MretSret.v` | `MRET` / `SRET` execution-body equivalence + `R_hart` CSR/PC/priv updates under matching xRET profile | `TrapEquivProjection.v`, `HartStateEquiv.v` | `INTEGRATED` (body-level, not fetch-to-tick) |
| `Q10` | `proofs/SailEquiv/StepEquiv_AluState.v`, `proofs/SailEquiv/StepEquiv_RHartPres.v`, `proofs/SailEquiv/StepEquiv_OpImmRHart.v` | Upgrade Bare step corollaries from `(R_pc /\ R_xregs /\ R_counters)` to full `R_hart h' s'` preservation; use the exact Sail endpoint and register frame | `HartStateEquiv.v`, `StepEquiv.v` | `INTEGRATED` for base ALU given both decoders and ITYPE with decode discharged |
| `Q10b` | `proofs/SailEquiv/StepEquiv_RegALURHart.v` | Discharge the decoders for RTYPE, RTYPEW, immediate shifts and ADDIW using the full-state base-ALU macro | `StepEquiv_OpImmRHart.v`, `RegALUComposition.v`, `ShiftImmComposition.v` | `INTEGRATED` |
| `Q4b` | `proofs/SailEquiv/CsrEquiv_StvalWrite.v` | Pair actual Sail `stval` writes and machine-mode `CSRRW` with RocqVM `csr_write`, preserving the supervisor CSR and GPR relations | `CsrEquiv_SupervisorRw.v` | `INTEGRATED` |
| `Q6b` | `proofs/SailEquiv/BExtEquiv_Zba.v` | Zba register execution bodies: `ADDUW`, `SH1ADD`/`SH2ADD`/`SH3ADD`, `SH1ADDUW`/`SH2ADDUW`/`SH3ADDUW` | `BExtEquiv_Op.v`, `ExecEquiv_Op.v` | `INTEGRATED` |
| `Q7a` | `proofs/SailEquiv/Sv39EquivPteRead.v` | W8 pure RAM response for Sail `Load PageTableEntry`, projected to `BusLoad W8 RPTW`; no checked-read/walker claim | `RamReadAdapter.v`, `SailCheckedRamRead.v` | `INTEGRATED` |
| `Q4c` | `proofs/SailEquiv/CsrEquiv_SepcScause.v` | Machine-mode `read_CSR`, `write_CSR`, and factored `doCSR` for `sepc` (`0x141`) and `scause` (`0x142`), preserving `R_supervisor_csrs` | `CsrEquiv_SupervisorRw.v`, `CsrEquiv_StvalWrite.v` | `INTEGRATED` |
| `Q6c` | `proofs/SailEquiv/BExtEquiv_Zbs.v` | Remaining `Zbs` register forms (`BCLR`/`BINV`/`BEXT`/`BSET`) and immediate forms (`BCLRI`/`BINVI`/`BEXTI`/`BSETI`) | `BExtEquiv_Op.v`, `XRegBridge.v` | `INTEGRATED` |
| `Q2b` | `proofs/SailEquiv/FloatEquiv_CmpClass.v` | RV64F/D `FEQ`/`FLT`/`FLE` and `FCLASS` (`S`/`D`) instruction bodies | `FloatEquiv_Op.v`, `SailBridge.v` | `INTEGRATED` |
| `Q6d` | `proofs/SailEquiv/BExtEquiv_Zbb.v` | Remaining `Zbb` register/word/extension/immediate-rotate forms (`MAX`/`MAXU`/`MIN`/`MINU`/`ROL`/`ROR`/`ROLW`/`RORW`/`SEXTB`/`SEXTH`/`ZEXTH`/`RORI`/`RORIW`) | `BExtEquiv_Op.v`, `XRegBridge.v` | `INTEGRATED` |
| `Q2c` | `proofs/SailEquiv/FloatEquiv_Cvt.v` | RV64F/D `FCVT` int↔float (`W`/`WU`/`L`/`LU` ↔ `S`/`D`) and `S`↔`D` conversion bodies | `FloatEquiv_CmpClass.v`, `FloatEquiv_Unary.v` | `INTEGRATED` |
| `Q9b` | `proofs/SailEquiv/PrivEquiv_MretSretMacro.v` | Full fetch-to-tick Bare quiescent macros (`mret_bare_quiescent_macro`, `sret_bare_quiescent_macro`) with `R_hart` preservation | `PrivEquiv_MretSret.v`, `StepEquiv_RHartPres.v` | `INTEGRATED` |
| `Q11` | `proofs/SailEquiv/FenceEquiv.v` | `FENCE`, `FENCE.I`, and `SFENCE.VMA` (abstract `flush_TLB` frame) body equivalence and `R_hart` preservation | `PrivEquiv_MretSret.v`, `HartStateEquiv.v` | `INTEGRATED` |
| `Q12` | `proofs/SailEquiv/LrScEquiv.v` | `Zalrsc` (`LR.W`/`LR.D`/`SC.W`/`SC.D`) reservation bridge, sequential RAM effects, and `Step_LR`/`Step_SC` correspondence | `AmoEquivRam.v`, `AmoEquivEffects.v` | `INTEGRATED` |
| `Q13` | `proofs/SailEquiv/EcallEbreakEquiv.v` | `ECALL` and `EBREAK` execution-body equivalence + trap/`R_hart` correspondence | `TrapEquivEntry.v`, `TrapEquivProjection.v`, `PrivEquiv_MretSret.v` | `INTEGRATED` |
| `Q14` | `proofs/SailEquiv/BExtEquiv_ZbbUnary.v` | `Zbb` unary/bit-counting/byte-perm ops (`CLZ`/`CTZ`/`CPOP`/`CLZW`/`CTZW`/`CPOPW`/`ORC.B`/`REV8`) | `BExtEquiv_Zbb.v`, `src/ISA/IntArith.v` | `INTEGRATED` |
| `Q15` | `proofs/SailEquiv/CsrEquiv_TrapCsrs.v` | Machine-mode `read_CSR`/`write_CSR`/`doCSR` for `mtvec` (`0x305`), `mepc` (`0x341`), `mcause` (`0x342`), `mtval` (`0x343`), `medeleg` (`0x302`), `mideleg` (`0x303`), `mie` (`0x304`) | `CsrEquiv_PlainRw.v`, `CsrEquiv_SepcScause.v`, `MachineRegisterEquiv.v` | `INTEGRATED` |
| `Q16` | `proofs/SailEquiv/CsrEquiv_SupervisorVecSatp.v` | Machine/Supervisor-mode `read_CSR`/`write_CSR`/`doCSR` for `stvec` (`0x105`), `satp` (`0x180`), `scounteren` (`0x106`), `senvcfg` (`0x10A`), `stimecmp` (`0x14D`) | `CsrEquiv_SupervisorRw.v`, `CsrEquiv_SepcScause.v`, `HartStateEquiv.v` | `INTEGRATED` |
| `Q17` | `proofs/SailEquiv/Sv39EquivWalkBody.v` | Step-by-step monadic reduction of `Sail._rec_pt_walk` at `S_Stage` (discharging `sail_ptw_trace_agrees`) + `translate_addr` wrapper | `Sv39EquivWalkRun.v`, `Sv39EquivPtw.v`, `Sv39EquivAddress.v` | `INTEGRATED (recursive success and covered fault paths)` |
| `Q18` | `proofs/SailEquiv/RvcEquiv_MoreOps.v`, `RvcEquiv_MoreImm.v`, `RvcEquiv_MoreReg.v`, `RvcEquiv_AluMacro.v` | Compressed (`RVC`) `ext_decode_compressed` + execution-body macros beyond `C.NOP`/`C.ADDI` (`C.LI`/`C.LUI`/`C.ADDI16SP`/`C.ADDI4SPN`/`C.SLLI`/`C.SRLI`/`C.SRAI`/`C.ANDI`/`C.MV`/`C.ADD`/`C.SUB`/`C.XOR`/`C.OR`/`C.AND`) | `RvcDecode.v`, `RvcAddiFullComposition.v`, `RvcBaseHalfwordFamilies.v` | `INTEGRATED (decode-to-body and full Bare macros for all 14 forms)` |
| `Q17a` | `proofs/SailEquiv/Sv39EquivAdFault.v` | Pair recursive RocqVM A/D faults with the successful Sail walk and Svade fault | `Sv39EquivWalkBody.v`, `Sv39TranslateWrapper.v` | `INTEGRATED` |
| `Q17b` | `proofs/SailEquiv/Sv39EquivCheckedPte.v` | Derive the checked Sail PTE read and trace under an explicit RAM protection profile | `Sv39EquivWalkRun.v`, `PmpEquivTorComplete.v` | `INTEGRATED` |
| `Q17c` | `proofs/SailEquiv/Sv39EquivCanonical.v` | Derive Sail's Sv39 address validity check from the RocqVM canonical predicate | `Sv39EquivAddress.v`, `Sv39TranslateWrapper.v` | `INTEGRATED` |
| `Q17d` | `proofs/SailEquiv/Sv39EquivTranslateFault.v` | Compose paired recursive walk faults through the full S-stage translation entry points | `Sv39EquivWalkBody.v`, `Sv39TranslateWrapper.v`, `Sv39.v` | `INTEGRATED` |
| `Q17e` | `proofs/SailEquiv/Sv39EquivTlbFill.v` | Verify Sail TLB fill, slot replacement and relation to RocqVM's inserted entry | `INTEGRATED` |
| `Q17f` | `proofs/SailEquiv/Sv39EquivTranslateReturn.v` | Verify successful S-stage PA return and stateful propagation through `translateAddr` | `INTEGRATED` |
| `Q17g` | `proofs/SailEquiv/Sv39EquivTlbHit.v` | Relate Sail's filled-slot lookup to RocqVM's entry match | `INTEGRATED` |
| `Q17h` | `proofs/SailEquiv/Sv39EquivTranslateSuccess.v` | Compose successful walks, fill and matching `translateAddr` results | `INTEGRATED` |
| `Q17i` | `proofs/SailEquiv/Sv39EquivTlbHitBody.v` | Verify Sail's permitted leaf hit body and its reuse by `translate` | `INTEGRATED` |
| `Q17j` | `proofs/SailEquiv/Sv39EquivTranslateHit.v` | Pair permitted cached translations and preserve the occupied-slot relation on fill | `INTEGRATED` |
| `Q17k` | `proofs/SailEquiv/Sv39EquivTlbMiss.v`, `Sv39EquivTranslateFault.v`, `Sv39EquivTranslateSuccess.v` | Extend canonical miss composition to occupied slots whose entries fail Sail's match | `Sv39EquivTlbHit.v` | `INTEGRATED` |
| `Q17l` | `proofs/SailEquiv/Sv39EquivTlbHitFault.v`, `Sv39EquivVmHitFault.v` | Pair cached permission and Svade A/D page faults with no PTE reads | `Sv39EquivTlbHitBody.v`, `Sv39EquivTranslateHit.v` | `INTEGRATED` |
| `Q17m` | `proofs/SailEquiv/Sv39EquivPtePmp.v`, `Sv39EquivPtePma.v`, `Sv39EquivProtectedPte.v`, `Sv39EquivProtection.v` | Related PMP/PMA profiles and checked PTE protection faults | `Sv39EquivCheckedPte.v`, `Sv39EquivTranslateFault.v` | `INTEGRATED` |
| `Q17n` | `proofs/SailEquiv/Sv39EquivPteBusFault.v` | Check whether a failed Sail PTE bus response produces a guest access fault | `Sv39EquivWalkRun.v`, `Sv39EquivPteRead.v` | `INTEGRATED (RAM abort and device error characterization)` |
| `Q17o` | `proofs/SailEquiv/Sv39EquivPmpScan.v`, `Sv39EquivPtePmp.v` | Relate arbitrary 16-entry PMP tables for supervisor PTE reads | `PmpEquivTorRun.v`, `HartStateEquiv.v`, `Sv39EquivProtection.v` | `INTEGRATED` |
| `Q17p` | `proofs/SailEquiv/Sv39EquivTlbInvariant.v`, `Sv39EquivWalkBody.v`, `Sv39EquivTranslateSuccess.v` | Track inherited G and establish and preserve the occupied-slot relation through reset and successful translation | `Sv39EquivTlbHit.v`, `Sv39EquivTranslateHit.v` | `INTEGRATED` |
| `Q17q` | `proofs/SailEquiv/Sv39EquivTlbFlush.v`, `Sv39EquivTlbFill.v` | Run the generated S-stage TLB flush and preserve the occupied-slot relation for all-address invalidation | `Sv39EquivTlbInvariant.v`, `FenceEquiv.v` | `INTEGRATED` |
| `Q17r` | `proofs/SailEquiv/Sv39EquivTlbFlushTag.v`, `Sv39EquivTlbFlushVa.v` | Compare canonical address-selective invalidation and preserve the TLB relation on surviving slots | `Sv39EquivTlbFlush.v`, `Sv39EquivTlbInvariant.v` | `INTEGRATED` |
| `Q17s` | `proofs/SailEquiv/Sv39EquivTlbQuery.v` | Choose a shared cached witness from the actual Sail lookup and compose a miss followed by a repeated query | `Sv39EquivTlbInvariant.v`, `Sv39EquivTlbHitFault.v` | `INTEGRATED` |
| `Q17t` | `proofs/SailEquiv/Sv39EquivCheckedPteAbort.v`, `Sv39EquivPtwAbort.v`, `Sv39EquivRootAbort.v` | Propagate the failed root RAM PTE transaction through the generated checked read, walk and translation entry point | `Sv39EquivPteBusFault.v`, `Sv39EquivProtection.v` | `INTEGRATED` |
| `Q17u` | `proofs/SailEquiv/Sv39EquivAbortTrace.v`, `Sv39EquivNonleafAbort.v`, `Sv39EquivDeepAbort.v` | Preserve preceding nonleaf reads and a RAM PTE abort at any Sv39 walk depth through translation | `Sv39EquivRootAbort.v`, `Sv39EquivProtection.v` | `INTEGRATED` |
| `Q17v` | `proofs/SailEquiv/Sv39EquivSfenceHandler.v`, `Sv39EquivSfenceExec.v`, `Sv39EquivSfence.v` | Compose all four SFENCE selector combinations through actual Sail execution and related hart and TLB state | `FenceEquiv.v`, `Sv39EquivTlbFlushVa.v` | `INTEGRATED` |
| `Q17w` | `proofs/SailEquiv/Sv39EquivClintMismatch.v` | Compare default CLINT PTE denial and the translation mismatch under permitting custom protection | `Sv39EquivPteBusFault.v`, `Sv39EquivTranslateFault.v` | `INTEGRATED` |
| `Q19` | `proofs/SailEquiv/InitHartEquiv.v` | Construct a configured Sail boot state satisfying `R_hart` and `R_bare_boundary` | `HartStateEquiv.v`, `StepEquiv.v` | `INTEGRATED` |
| `Q20` | `proofs/SailEquiv/RvcEquiv_WordOps.v` | Symbolic paired decode and Sail execution lowering for `C.ADDIW`, `C.SUBW`, `C.ADDW` | `RvcEquiv_AluMacro.v` | `INTEGRATED` |
| `Q21` | `proofs/SailEquiv/CsrEquiv_DecodeMscratch.v` | Pair both decoders for `mscratch`, all six CSR forms and all source fields with `rd` x0 or x1 | `CsrComposition.v`, `CsrDecodeMcountinhibit.v` | `INTEGRATED` |
| `Q22` | `proofs/SailEquiv/InitBootArgsEquiv.v` | Check the generated Sail boot-argument writes and compare the RocqVM DTB parameter | `XRegBridge.v`, `src/Machine/Virt.v` | `INTEGRATED` |
| `Q23` | `proofs/SailEquiv/WfiEquiv_MacroMismatch.v` | Check a concrete paired WFI boundary and its observable mismatch | WfiEquiv.v, SailMacro.v | `BASELINE VERIFIED` |
| `Q24` | `proofs/SailEquiv/InitHartEquiv_Translation.v` | Relate the configured boot TLB and add a reusable successful-fetch profile | InitHartEquiv.v, Sv39EquivTlbInvariant.v | `INTEGRATED` |
| `Q25` | `proofs/SailEquiv/RvcEquiv_WordMacro.v` | Instantiate both Bare fetch-to-tick macros for compressed word arithmetic | RvcEquiv_WordOps.v, RvcEquiv_AluMacro.v | `INTEGRATED` |
| `Q26` | `proofs/SailEquiv/BoundarySafetyTransfer.v` | Lift one-step Sail-to-Hart simulation through finite schedules to observation safety | MacroSchedule.v, SeqMacro.v | `INTEGRATED` |

| `Q27` | `src/Base/Types.v`, `src/ISA/Hart.v`, `src/Exec/Runner.v`, `SeqMacro.v` | Align WFI entry, waiting, wake and forced exit with Sail | Q23 | `INTEGRATED` |
| `Q27a` | `WfiEquiv.v`, `WfiEquivWake.v` | Port wait-entry and wake lemmas to exact PC correspondence | `WfiEquiv_MacroMismatch.v` | `INTEGRATED` |
| `Q27b` | `IrqEquivActive.v`, `IrqEquivMtiComposition.v` | Carry the active-hart guard through MTI composition | `WfiEquiv_MacroMismatch.v` | `INTEGRATED` |
| `Q27c` | `WfiEquiv_MacroAgreement.v` | Check the repaired WFI boundary on real RAM and Sail runs | `WfiEquiv_MacroMismatch.v` | `INTEGRATED` |

| `Q27d` | `WfiEquiv_EntryMacro.v` | Preserve full `R_hart` through WFI entry and one clock tick with the matched active body | `WfiEquiv.v`, `ClockBridge.v` | `INTEGRATED` |

| `Q27e` | `WfiEquiv_IdleSail.v` | Pair an idle WFI round through the actual Sail wait body and clock tick with full `R_hart` preservation | `WfiEquiv_EntryMacro.v`, `WfiEquivWake.v` | `INTEGRATED` |
| `Q27f` | `TryStepSuccess.v`, `WfiEquiv_WakeMacro.v` | Pair successful wake and retirement with full `R_hart` | `WfiEquiv_IdleSail.v` | `INTEGRATED` |
| `Q27g` | `WfiBoundary.v`, `WfiEquiv_ActiveBody.v`, `ActiveOpImm.v` | Check saved WFI state and run the actual 32-bit active dispatch of WFI | Q27d, Q27f | `INTEGRATED` |
| `Q27h` | `WfiEquiv_BareMacro.v` | Pair both actual executable-RAM fetches and WFI entry through the common clock boundary | Q27d, Q27g | `INTEGRATED` |
| `Q27i` | `WfiEquiv_WakeMacro.v`, `WfiEquiv_EntryMacro.v` | Derive the actual pending-wake body and its retirement from related IRQ reads and the saved WFI state | Q27f, Q27g | `INTEGRATED` |



| `Q28` | `src/ISA/Sv39.v`, `src/Exec/Runner.v`, `Sv39Equiv_GTrace.v`, `Sv39Equiv_GFilter.v`, TLB correspondence | Record inherited G at fill; share matching and invalidation across ASIDs | Q17p–Q17v | `INTEGRATED` |
| `Q29` | `src/Bus/CLINT.v`, `src/Machine/Virt.v`, `src/Exec/Runner.v`, `ClintEquiv_Profile.v` | Pair the single-hart Sail CLINT address and width rules in both RocqVM routers | Q17w | `INTEGRATED` |
| `Q30` | `MacroSchedule.v`, `BoundarySafetyTransfer.v`, `WfiEquiv_MacroAgreement.v` | Carry admissible clock and platform inputs in schedule induction and check the concrete no-tick obstruction | Q26, Q27c | `INTEGRATED` |
| `Q31` | `TlbBoundaryPolicy.v` | Check a direct-mapped S-stage hit/miss policy and its simulation in the relaxed set TLB | Q28 | `INTEGRATED` |
| `Q32` | `TryStepIllegal.v` | Run the generated active or waiting illegal-instruction postlude through a matching exception handler and clock tick | Q27f | `INTEGRATED` |
| `Q33` | `src/ISA/CSR.v`, `CsrEquiv_SepcScause.v`, `CauseLegalizationFixture.v` | Match the configured `mcause` and `scause` write legalizers and check accepted and rejected encodings | CSR trap registers | `INTEGRATED` |
| `Q34` | `MacroSchedule.v`, `BoundarySafetyTransfer.v` | Compose a hart macro with a platform advance and carry both bus states through schedule induction | Q29, Q30 | `INTEGRATED` |
| `Q35` | `ClintEquiv_Inputs.v` | Derive related pre-step clock, MSIP and MTIP inputs from the single-hart CLINT state | Q29, Q34 | `INTEGRATED` |
| `Q36` | `ICacheBoundary.v`, `BareFetch.v` | Relate cached bytes to RAM and preserve the relation on a halfword fill | Bare fetch, FENCE.I | `INTEGRATED` |
| `Q37` | `CauseLegalizationFull.v` | Prove generated and handwritten cause legalization agree for every 64-bit CSR write | Q33 | `INTEGRATED` |
| `Q38` | `ClintEquiv_TimerW8.v`, `ClintEquiv_Inputs.v` | Pair both timer registers' W8 accesses, the board clock step and the architectural time read | Q29, Q35 | `INTEGRATED` |
| `Q39` | `MisaPreservation.v`, `InitHartEquiv_Translation.v` | Preserve MISA through all handwritten hart steps and establish the new cache and device relations at boot | Q24, Q27g, Q31, Q35–Q36 | `INTEGRATED` |
| `Q40` | `IrqEquivMtiFullState.v`, `EcallEbreakEquiv.v` | Preserve full `R_hart` through the machine timer trap writes, PC commit and matching cycle | Q27b, MTI trap fragment | `INTEGRATED` |
| `Q41` | `CsrEquiv_TrapCsrs.v`, `CsrEquiv_SepcScause.v` | Run actual generated cause CSR writes with the exact source result, including rejected encodings | Q33, Q37 | `INTEGRATED` |
| `Q42` | `src/Base/Platform.v`, `src/ISA/Hart.v`, `src/Exec/Runner.v`, `ScalarAccessPolicy.v` | Check one translated range at a time, preserve prior effects and preflight store PMP | Scalar misalignment finding, Q31 | `INTEGRATED` |
| `Q42a` | `ScalarAccessGeometry.v`, `ScalarAccessSourceGeometry.v` | Prove the generated virtual and physical scalar split geometry | Q42 | `INTEGRATED` |
| `Q42b` | `MisalignedPmaBoundaryFixture.v`, `ScalarAccessRunnerFixture.v` | Check RAM-edge denial, successful misaligned RAM access and cross-page partial store | Q42 | `INTEGRATED` |
| `Q43` | `BoardMmioObservation.v` | Retain the SIG version-store payload alongside the run and its MMIO projection | BoardMmioTrace.v | `INTEGRATED` |
| `Q44` | `SailScalarPhysicalBus.v` | Handle ordinary Sail RAM and ROM requests of 3, 5, 6, or 7 bytes | SailPhysicalBus.v, Q42a | `INTEGRATED` |
| `Q45` | `ScalarAccessRamBytes.v`, `ScalarAccessRamWriteBytes.v`, `ScalarAccessSailPma.v` | Pair typed RAM replies, source bus executions and final bytes for nonstandard widths. Relate ordered PMA lookup and the generated scalar access check | Q42a, Q44 | `INTEGRATED` |
| `Q46` | `ScalarAccessPmpScan.v`, `ScalarAccessSailPmaFault.v` | Pair the full scalar PMP scan from related entry decisions and return early with the checked Sail physical fault | Q42, Q45 | `INTEGRATED` |










---

### Q9 follow-up

The xRET theorems match `exec_mret`/`exec_sret` with a successful Sail
instruction body and `nextPC` installed as PC. Keep the explicit EPC
alignment and SD consistency hypotheses until they are derived from
reachability; MRET additionally needs legal MPP, MPV clear, and `misa.U`,
while SRET needs `misa.S` and the stated privilege/TSR guard. The next
composition must account for the actual fetch, PC commit and retirement
counters; the illegal-case body lemmas do not compose the trap macro.

### Q30 shared macro schedule

The low-level Sail macro lets its caller skip `tick_clock`. At the
concrete clean WFI boundary, either argument to `exit_wait` reaches the
same waiting PC. If the external tick is omitted, the RocqVM macro
still increments `mcycle` and every Sail macro under that policy leaves
it at zero. Thus no result satisfies exact `R_hart` for that RocqVM step.
The checked witness is `wfi_machine_macro_without_tick_disagrees`.

The abstract schedule and safety transfer now carry an admissibility
premise checked at each Sail pre-state. `macro_clock_inputs_agree`
requires one tick per selected hart boundary and equality between the
handwritten `input_mtime` and Sail's pre-step `mtime`. This still
allows clock inhibition in the two models. A full board instantiation
must derive the interrupt snapshot and both clocks from related device
states. The current schedule and safety theorems remain conditional on
a matching one-step simulation. The observation receives the selected Hart
bus transactions as well as the Sail events, so an instantiation can
compare synchronous MMIO.

### Q27g Saved WFI state

`R_hart` relates the architectural PC and the wait indicator. Changing
Sail's saved `nextPC` leaves `R_hart` valid. `R_wfi_boundary` adds the
saved instruction bits, WFI wait reason, and fallthrough PC. A matching
WFI entry establishes these facts, and the wait clock preserves them.
A checked concrete forced wake with the wrong saved fallthrough shows
why the invariant is needed even on the common clock schedule. RocqVM
resumes at `0x80000004` while Sail resumes at the supplied `0x80000008`.

The generated `ext_decode` maps the concrete WFI word to `WFI`.
The shared active dispatch theorem commits the saved fallthrough and
returns the generated WFI wait result after a matching real fetch.
It handles both Machine and Supervisor and leaves the interrupt,
fetch protection, and translation premises explicit. The Bare macro
combines that dispatch with both models' actual fetches. From the
quiescent aligned Machine profile it preserves full `R_hart` and
establishes the saved WFI invariant with the unchanged RAM image. The
pending-wake macro now derives the generated wait body from the matching
pending read and supplies the saved fallthrough and retirement latch
from the boundary relation.

### Q33 Cause CSR legalization

From a clean Bare machine boot with `mcause = 0`, `CSRRW x0, mcause, x1`
with `x1 = 14` previously stored 14 in RocqVM. Sail treats this machine
exception code as reserved and retains the old value. Sail uses a
different rule for `scause`: it accepts any code at most 31 before
checking the common cause table.

`csr_write` now applies `legalize_cause_rva20s64` to both registers.
The helper implements the configured standard exception and interrupt
assignments and retains the old value on rejected encodings. The Runner
calls the same CSR write function. The source change affects CSR writes;
the trap-entry code still records the actual trap cause. The fixtures
check accepted and rejected exception and interrupt encodings, including
the `scause` low-code shortcut. A symbolic check exhausts all 64
low-six-bit codes for both interrupt flags and both CSR destinations,
with the old CSR value arbitrary. It exposed hardware-error code 19,
which the configured Privileged ISA 1.12 rejects for `mcause`.
The corresponding source case and regression now reject it as well.
The high-case proof now relates both sign-extended generated masks
and shows that a nonzero high cause field bypasses the supervisor
shortcut. Together these cases establish
`legalize_cause_rva20s64_agrees` for every 64-bit write.

### Q34 Platform state in finite schedules

The generic finite schedule carries separate RocqVM and Sail bus states.
The observation can use both states and both transaction traces after
each architectural boundary. The RocqVM derivation explicitly composes
the hart macro with a platform advance, so a board can choose its
`Sys_ClintTick` after the CPU accesses. The abstract safety transfer
preserves the resulting state relation and still requires the one-step
simulation for the chosen board.

### Q35 CLINT clock and interrupt snapshots

The related hart-zero CLINT state derives the same pre-step `mtime`,
MTIP comparison, and MSIP bit for both RocqVM board paths and Sail.
The proof also runs the generated clock and software-interrupt reads.
For that MSIP read, the separate Sail signal-device MSIP is clear.
The board macro supplies one tick and the current time. A corresponding
`Sys_ClintTick` preserves the device relation, and the actual Sail
`time` CSR read returns the same pre-step sample when accessible in
nonvirtual mode. External interrupt pins remain part of the platform
relation. The W8 `mtime` and `mtimecmp` loads and stores agree and both
stores preserve the device relation.

The concrete executable-RAM `LD` fixtures also passed through both the
generated Sail macro and Runner. At `0x02000000` with MSIP set, the
Sail profile loads 1, while default QEMU virt loads zero. At
`0x02000008`, Sail and the Sail-profile Runner take load access fault 5
with that address as trap value. Default QEMU virt loads zero.

### Q36 Instruction cache

The I-cache boundary invariant relates each present byte to the RAM byte
at its physical address. It makes every cached halfword hit agree with
RAM. Filling from a RAM halfword preserves all related bytes, including
overlapping neighboring halfwords. The empty cache installed by
FENCE.I is coherent. For a Bare fetch with the stated aligned address,
permissions and RAM ranges, every valid RocqVM cache or RAM path now
returns the RAM-decoded compressed or base word, leaves RAM intact, and
preserves the cache relation. RAM writes and wider boundary preservation
still require explicit handling.

Both compressed and base Bare RAM fetch now have explicit bus-backed
witnesses with their exact cache fills and a coherent post-fetch cache.
A store whose byte range misses every cached instruction byte also
preserves the cache relation.

### Q39 Boot boundary invariants

The configured boot state establishes the architectural relation, the
empty exact S-stage slot relation, coherence of the empty instruction
cache, and the active WFI-state invariant. At hart zero the initialized
CLINT registers also agree. Successful CSR writes preserve RocqVM's
configured MISA. This extends to every hart step and to paired
hart/bus steps, including traps and floating-point state updates.

### Q40 Machine timer trap state

The exact machine trap write fragment, PC commit and selected tick
preserve full `R_hart` for MTI. The mstatus proof derives SD agreement
from canonical incoming SD and clear MPV and GVA fields. The boundary
also requires aligned EPC, an active hart and an unfiltered destination
clock. The trap-state framing proof is shared with the synchronous
trap development.

`paired_mti_macro_R_hart` now connects that fragment to the actual Sail
IRQ update, arbitration, pending interrupt dispatch, PC commit and
event and cycle postludes. The RocqVM interrupt takes no bus
transactions, Sail leaves the RAM unchanged, and the states after the
two complete macros satisfy `R_hart`. The bidirectional theorem
covers every macro outcome in this interrupt profile. The source rule
excludes instruction execution once the MTI is selected, and the Sail
macro has a unique outcome for the fixed adapter.

### Q41 Cause CSR writes

The configured legalization equivalence now supplies the result of the
actual generated write to `mcause` and `scause` in Machine mode. For
each 64-bit write, the observed result and the stored value agree with
the source `csr_write` result. This proof includes encodings where
legalization retains the old value.

### Machine ECALL and EBREAK macros

The exact active Sail path now composes decoding and execution of
32-bit Machine ECALL and EBREAK with exception delegation, trap
entry, PC commit and one clock tick. The paired Bare RAM macro
constructs both fetches and the RocqVM trap and preserves the full
`R_hart` relation. The checked profile requires quiescent interrupts,
permitted aligned fetches, canonical SD, clear MPV and GVA, a legal
`mtvec` mode, and an unfiltered machine clock.

### LR/SC reservation state in the generated model

The pinned Sail C++ runtime retains an address and validity bit. The
configured model accepts addresses in the same eight-byte granule and
clears the reservation on non-faulting SC. The former Rocq package
left the reservation writes opaque and typed its match query as a pure
function of an address. The old checked witness
`generated_match_reservation_cannot_span_boot_and_lr` instantiated
`one_matcher_cannot_model_empty_and_lr` with that pure function.
It could not satisfy both empty boot and successful LR at the same
address.

Rocq generation now specializes those platform operations to a typed
optional reservation address. The pinned C++ runtime remains the
reference for the implementation. A stateful query compares reservation
granules, LR installs the address, SC clears the state, and WFI ignores
reservation validity. The actual generated definitions type-check, and
the checked primitive reservation round executes LR's reservation
write, the SC match query, and cancellation in order. The proof derives
that aligned LR.W and LR.D fit the configured granule. The separate
`sail_rva20s64_exact_sc_platform` profile uses the runtime's deterministic
SC policy. The existing architectural platform permits spurious SC
failure, and Runner already uses the exact match test.
The LR/SC adapter checks address, access kind, width, and tag count, and
handles the SC address announcement. The three-instruction fixture
executes LR.W, successful SC.W, and failed SC.W without a reservation.
Generated Sail and Runner agree on the sign-extended load, SC return
values, final RAM bytes, and reservation installation and cancellation.

### Translation fills on faulting accesses

A successful translation can fill the TLB before an access fault.
A concrete Runner fixture with PC 0x1ffffe translates and reads the
first halfword, then faults at 0x200000. The old implementation returns
cause 12 and the right trap value but drops the first translation.
The repaired fixture produces the same trap and retains the first
TLB entry. The relational and executable fetch, load and store fault
results now carry the last TLB state. Recursive accesses forward it
across a later failing halfword or chunk, and trap entry uses that
state. Atomic translation and protection faults likewise keep the
latest state. Runner also retains the translation on atomic bus faults.
The relational step rules still need atomic bus-fault cases.

### Boundary observations and compressed breakpoints

`SailStepObservation.v` extracts the actual generated dispatcher result
from a completed macro run. It preserves the exact event prefix before
the postlude and tick, even when counter inhibition prevents retirement
from being inferred from `minstret`. The classifier and the handwritten
observation relation remain to be assembled.

The generated compressed decoder emits `C.EBREAK` for `0x9002` at the
configured MISA. Concrete fetch-to-clock fixtures at both halfword
alignments agree between Sail and Runner on cause 3, the exception PC
and trap value, one cycle, and zero retired instructions.
The symbolic Machine-mode macro in `EcallEbreakEquiv_RvcActiveMacro.v`
derives the configured decode, `ExecuteAs EBREAK`, trap handler,
PC commit, and one tick from the stated fetch and interrupt runs.

### Q31 S-stage TLB policy

The previous relation ensures that each occupied Sail S-stage slot has
a witness in the RocqVM set. It permits extra set entries. The checked
collision fixture fills virtual pages 0 and 64 into the same Sail slot.
The second fill removes the first page from the slot, so a Sail query
misses there, while the RocqVM set still offers a hit for the first page.

`TlbBoundaryPolicy.v` relates occupancy at each direct-mapped S-stage
index, pairs selected Sail lookup hits and misses, and preserves exact
occupancy through matching fills and SFENCE selectors. The
`translate_addr_slots` relation checks the indexed slot before choosing
a hit or walk. Its refinement theorem preserves the address or fault,
the page-table bus trace, and inclusion of the occupied slots in the
relaxed set. An exact
sequential macro must use the corresponding selected policy throughout
its fetches and accesses. The soundness direction can choose those
steps in the relaxed model.

### Q32 Illegal-instruction postlude

The generated active decoder and the waiting WFI TW branch can both
return an illegal-instruction result. The shared proof also covers
execution traps and fetch faults. It pairs the corresponding handler,
commits the PC, and executes the non-retiring postlude. The illegal
instruction wrapper adds the clock tick.
It assumes a matching handler run; full trap-entry state agreement is a
separate obligation.

### Q29 CLINT device profile

Sail reads the current hart's MSIP for a 4-byte or 8-byte load at
`0x02000000`. In the prior RocqVM board a W8 load returned zero even if
MSIP was set. At `0x02000008`, an unmapped location on a one-hart board,
Sail sends an access fault and the RocqVM QEMU virt router returns zero.
An ordinary naturally aligned `LD` can observe either difference
with the same executable RAM, clock and registers.

The single-hart `sail_clint_virt_config` uses Sail's aperture and accepts
only the mapped widths. It services W4 and W8 at MSIP, W4 or W8 at each
timer register's base, and W4 at each timer's upper half. The MSIP store
changes only bit zero, and holes fault on loads and stores. The
relational router and Runner use the same transaction function.
`qemu_virt_config` retains its existing device behavior, including the
Q17w zero-fill and PTE-protection witness. The new profile covers CLINT
for hart zero. A general MMIO comparison also needs related PMA and PMP,
a clock and interrupt snapshot relation, and a typed observation of the
Sail device transaction.

### Q28 effective global bit in Sv39

The previous RocqVM TLB used the leaf PTE's G bit. Sail ORs the G bits
of all visited PTEs. When an ancestor had G set and the leaf cleared G,
the earlier lookup and SFENCE proofs showed two consequences: Sail could
hit in another ASID, and the same ASID-scoped fence could leave a Sail slot
with no RocqVM witness. The original leaf PTE remains intact in RocqVM.
Successful relational walks compute effective G from the W8 PTE read trace.
The executable Runner propagates G as it descends through the page tables.
Both record the resulting bit in the TLB, where lookup and SFENCE use it.

The relation now compares effective G exactly. The scoped-flush proofs
preserve the occupied-slot relation, and lookup selects a matching witness
without an ASID/global compatibility premise. A checked Runner reduction
walks from an ancestor with G set to a leaf with G clear and returns PA
`0x80200000`. The inserted entry retains the raw leaf's clear bit and
satisfies the cache match predicate for another ASID. Sail's direct-mapped replacement and RocqVM's set retention
remain distinct and are covered by the one-way occupied-slot relation.

### Q17 and Q18 follow-ups

- For the stated S-stage profile, `sv39_translate_canonical_success_agrees`
  pairs a successful canonical TLB miss through `translateAddr`, including
  the physical address, PTE reads, and both TLB updates. The fill proof
  computes the modified Sail slot and preserves other slots and registers.
  `R_sv39_tlb_walk_fill` preserves the correspondence from occupied Sail
  slots to RocqVM entries. `sv39_translate_cached_success_agrees` covers
  permitted hits for matching entries selected by the Sail hash, for all
  three page sizes. The entry relation compares effective G exactly
  across both models. RocqVM's set can retain an entry evicted by the
  Sail direct map.
- The fault composition covers noncanonical addresses and the covered
  canonical TLB-miss faults, comparing the exception code, virtual address
  and PTE reads. The TOR entry 0 RAM profile derives successful per-level
  PTE read evidence. The `_agrees_on_miss` theorems extend canonical success
  and fault composition to occupied slots that fail the full Sail match.
  `sail_sv39_related_tlb_misses_from_no_match` derives a Sail miss from
  `R_sv39_tlb` and absence of matching RocqVM entries, with the selected
  S-stage slot's exact effective-G relation.
  `sv39_translate_cached_fault_agrees` pairs denied permissions and Svade
  A/D faults with matching page-fault codes and virtual addresses and no PTE
  reads. The RocqVM cached-fault characterization applies when translation
  is active and the address is canonical.
- Q17m compares aligned W8 PTE protection for related ordered, nonwrapping
  PMA tables, including overlapping entries, and all-OFF, TOR0, and
  OFF/TOR1 PMP configurations. The two TOR profiles cover no match,
  partial match, denied permission, and allow. On a canonical miss,
  `sv39_translate_protection_fault_agrees` pairs a denial at any visited level
  and retains all successful preceding PTE reads.
- Q17o extends the protected PTE profile to arbitrary related PMP tables
  under the architectural 54-bit NAPOT address bound. It proves all four
  address modes, first-match priority with overlaps, and denial on a
  partial match. The bound holds at reset and is preserved by the PMP CSR
  update helpers. The existing `R_pmp` CSR relation supplies the matching
  configuration and address bytes.
- Q17p tracks the G bits of all PTEs read by a successful walk. Reset
  establishes `R_sv39_tlb_well_formed`, and the actual fill on a canonical
  miss preserves it. Q28 records the same effective G in RocqVM, including
  when a nonleaf supplies G and the leaf clears it.
- Q17q and Q17r compute the generated S-stage flush's exact slot
  transformation. The occupied-slot relation survives all-address
  invalidation and invalidation by canonical VA, with wildcard or
  specified ASID. Both use the effective G stored at fill.
- Q17s selects a shared cached witness from Sail's actual lookup and the
  TLB invariant. A permitted miss followed by an immediate identical query
  returns the same physical address on both sides. The second query issues
  no PTE read.
- Q17t propagates an injected failure on an allowed root RAM PTE read to
  the two architectural translation entry points under the checked
  protection profile. The attempted W8 RPTW transaction agrees. Sail
  terminates with `exit` while RocqVM produces a guest access fault. A
  terminal Sail failure excludes a completed Sail run from the same
  starting state and effect handler.
- Q17u extends the checked injected RAM abort through all three Sv39 walk
  depths. Each preceding successful nonleaf PTE read appears in order.
  The last transaction is the selected W8 RPTW attempt with `BusFault`.
  Earlier reads must pass PMP/PMA and be outside the injection predicate.
- Q17v connects the four VA and ASID selector combinations to the generated
  Sail SFENCE.VMA instruction body and the RocqVM step. The successful case
  relates the post-flush TLB and the hart at the explicit PC advance. A
  selected VA must be canonical. ASID-scoped flushes use the exact
  effective-G relation introduced by Q28. The privilege-denial theorem pairs
  the Sail body's illegal-instruction return with RocqVM's trap step.
  The x0/x0 form establishes an empty related S-stage TLB from arbitrary
  initial contents. With a successful walk certificate, the first
  subsequent query refills it, and an immediate replay returns the same
  physical address without reading a PTE.
- Q17w proves the concrete QEMU virt CLINT hole at `0x02000008` returns
  zero on the RocqVM router and cannot produce `BusFault`. The default
  board PMA and related Sail PMA reject it before the device read. Under
  related PMP/PMA settings that allow the read, the two architectural
  translation entry points produce a page fault in RocqVM and an access
  fault in Sail for the same root PTE address.
- Q17n proves that a Sail RAM abort follows the generated `exit` branch.
  The failure-prefix projection records its attempted W8 RPTW transaction.
  `sv39_translate_bus_fault_requires_new_observation` rules out exact agreement
  with any RocqVM translation trace containing a failed PTE read in the current
  completed-run projection. The aligned Sail device path propagates MMIO
  guest errors after protection passes. The concrete CLINT hole witnesses
  that error at the MMIO boundary. A checked PTE access to it requires a
  configuration permitting PTE reads in CLINT.
- Q18 covers all 14 listed forms from decode through one clock tick,
  under the quiescent Bare RAM machine-mode profile, with PC modulo 4
  equal to 0 and 2. `rvc_c_lui_encoding` proves the `C.LUI` decoder and
  `UTYPE` result needed by the two macros in `RvcEquiv_AluMacro.v`.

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

### Sail signal-generator routing

The legacy CLINT-only Virt profile still maps 0x0C000000 to the PLIC.
A fetch-to-clock fixture for `LW x3,0(x1)` at that address returns zero
under that board and 0x00010001 under generated Sail. The new
`sail_rva20s64_board_config` selects the Sail signal generator alongside
the hart-zero CLINT. Its relational router and Runner use the same
transaction function. Version and platform-register accesses are
word-sized and the configured guest offset faults. The platform register
updates the MSI, MEI, SEI, and SSI inputs, and rejects reserved enable
bits. SIG state survives other bus routes and the platform tick. Tests
check the original discrepancy, agreement on the new board, and the
set, clear, and reserved-bit write cases in both models.

### Supervisor timer pending after disabling STCE

Generated `update_mip` writes STIP while STCE is set. When STCE is clear
it leaves the last stored STIP bit in place. A checked transition
materializes an expired supervisor timer, clears STCE via the generated
CSR write, and reads 0x20 from `mip` on the next update. Previously the
handwritten step exposed the old software STIP bit, which was zero.

The CSR step and Runner now latch the pre-instruction timer sample
into software STIP when a successful `menvcfg` write disables STCE.
The Runner fixture executes the actual `CSRRW x0,menvcfg,x0` instruction
and observes PC + 4, cleared STCE, and retained STIP.


### Direct-map translation at the instruction boundary

The earlier Runner path walked on every translated access. The earlier
relational walker could retain entries after Sail evicted them from a
colliding slot. `translate_addr_direct` and the Sail branch of `exec_translate`
now implement the same Sail-board policy. Both use the low-six VPN
index, check the selected entry for a hit, and replace that slot after
a successful walk. The Sail board selects these entry points for
instruction fetch, data accesses and atomics. The general RocqVM model
still covers a walk or a hit from its relaxed TLB set.

`DirectTlbRunnerFixture.v` checks that VPN 1 and VPN 65 collide, that a
successful second walk evicts the first entry, and that replaying a
resident translation needs no page-table traffic. `DirectTlbInvariant.v`
links the index to the generated S-stage hash. The exact slot/set bridge
and fetch theorems also carry the first fill through a later fault.

The relational atomics now have a bus-fault rule downstream of successful
translation and protection. Runner preserves the reservation through a
failed SC bus response, in line with the generated SC error branch. A
nonfaulting completed SC still clears it. These cases are separate from
an SC that finds no matching reservation.

### Architectural observations and physical effects

`SeqMacroOutcome.v` records the source outcome at the instruction
boundary and retains the original bus transactions. The erase/add
lemmas connect it to the unlabelled macro for both translation policies.
`BoundaryOutcomeAgreement.v` decodes the generated `Step` into the same
retirement, trap and WFI observations, including the exception value.
`SailPhysicalBus.v` implements RAM and boot-ROM effects with a typed
answer, RAM writes, faults, address announcements and barriers.
`BoardMmioTrace.v` selects CLINT and SIG transactions, projects store
values to the access width and proves that RAM traffic has an empty MMIO
projection. `SailPhysicalBusEmbed.v` reuses the checked plain RAM
Sail runs and macros with the board handler. Device operations run
inside generated Sail. A full MMIO trace bridge must carry the device call's arguments and reply, including cases like the
SIG version store whose internal register trace omits the write value.

`SailBoardInputs.v` checks the current timer sample, combined
software-interrupt input and a shared board tick. The added interrupt
lemmas derive the exact `mip` word from the six-bit invariant, run the
generated M/S/U enable latches, and connect selected cause and target
privilege to the source priority policy. Establishing and preserving
all the associated boundary premises is still part of the general
step proof.



`DirectTranslationBisim.v` checks the converse slot/set translation
projection and exact SFENCE filtering. `HartTranslationPolicy.v` lifts
whole labelled macros between the direct and legacy translators when all
fetch and data accesses use Bare addresses. This lets the checked Bare
instruction-family results be reused when selecting a translation policy.

`ActualResetRHart.v` checks the generated reset and boot setup from the
configured register seed, including both register banks, all PMP entries,
the architectural CSR projections and the clean boundary. The proof uses
the actual generated computation and permits unrelated reset writes to
fields outside `R_hart`.

### Q42 Scalar misalignment and physical access ordering

At baseline `591f592`, the Bare Machine-mode fixture stores eight bytes
at `0xfffffffc`, four bytes below the RAM limit. Sail reported cause 7
with `mtval = 0xfffffffc` and left the last four bytes zero. The earlier
Runner reported `mtval = 0x100000000` and left `0x44332211` in RAM after
four store-buffer drains. The fixture retains the older behavior on the
CLINT-only profile and checks agreement on the repaired Sail board.

The Sail board now translates each virtual range once, splitting at a
4 KiB boundary only when paging is active. The relational hart and
Runner both check PMA for the entire translated range, use uniform
physical chunks and check every store chunk's PMP permission before
writing that range. On a cross-page store the first fragment reaches
RAM before the second translation. A checked Sail/Runner fixture makes
the first fragment overwrite the second page's leaf PTE. Both observe
a page fault at `0x1ff000` and the updated PTE. A second fixture checks
that a denied later PMP chunk produces the same trap address and leaves
RAM intact. A successful Bare `LW` and `SW` fixture compares the loaded
word, final RAM bytes, trap state, PC and Sail's physical chunk widths.

`ScalarAccessGeometry.v` proves both generated splitters. The paired
source lemmas cover both paging choices, order and width of native
chunks, and normalization of aligned 3-, 5-, 6- and 7-byte RAM requests
after a single whole-range PMP check. `ScalarAccessPolicy.v` constructs
the relational PMA/PMP fault steps and the trace order of a first
fragment followed by a failed second translation.

### Q43 and Q44 Physical effects and MMIO observations

`BoardMmioObservation.v` pairs the generated SIG version-store call
with the routed board transaction. The exact Sail trace contains a
hart-ID read, and the paired transaction supplies the width-truncated
store payload. The generated general MMIO call still has the existing
`plat_term_write` assumption.

`SailScalarPhysicalBus.v` interprets the generated untagged scalar
requests of 3, 5, 6 or 7 bytes using byte-count RAM writes and RAM/ROM
reads. The generated three-byte read/announce/write fixture checks the
request sizes, read value and affected RAM bytes.

### Q45 RAM byte effects and related PMA tables

`ScalarAccessRamBytes.v` constructs the normalized source read and
successful bus trace for the same RAM bytes as the typed Sail reply.
`ScalarAccessRamWriteBytes.v` checks the whole-range PMP decision,
source buffering and successful byte drains. The drains leave the same
RAM map as the raw Sail write. Both assume the stated valid RAM range
and a clean buffer. `ScalarAccessSailPma.v` checks ordered lookup for
related nonwrapping PMA tables, including overlapping regions, and
relates the generated scalar check to `pma_check_range`. Successful
ordinary regions have granule zero and no scalar alignment exception.
The shared region-containment lemma also supplies the existing PTE check.

### Q46 Scalar PMP and protection denial

`ScalarAccessPmpScan.v` checks the generated 16-entry scan at arbitrary
scalar byte counts and all three privilege modes from related PMP
configuration and address-match evidence for each entry. It accounts
for first-match priority, partial matches, the default decision and
the M-mode bypass of unlocked entries. `ScalarAccessSailPmaFault.v`
checks the PMP priority branch after a PMA denial. The generated
checked read and store address announcement preserve the checker's
state and trace and return the physical exception before data effects.

A full step proof still needs to derive scalar PMP match evidence from
the general register relation and compose the ranges through
translation, protection, the trap/retirement postlude and the clock.
It also needs MMIO call observation through the dispatcher and
preservation of `R_hart`.
