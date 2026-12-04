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

## 3. Current Progress Snapshot (~85%, milestone estimate)

- **The `_CoqProject.proofs` build with 208 proof files passes** via serial `make -f Makefile.proofs -j1`.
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

---

### Q9 follow-up

The xRET theorems match `exec_mret`/`exec_sret` with a successful Sail
instruction body and `nextPC` installed as PC. Keep the explicit EPC
alignment and SD consistency hypotheses until they are derived from
reachability; MRET additionally needs legal MPP, MPV clear, and `misa.U`,
while SRET needs `misa.S` and the stated privilege/TSR guard. The next
composition must account for the actual fetch, PC commit and retirement
counters; the illegal-case body lemmas do not compose the trap macro.

### Q17 and Q18 follow-ups

- For the stated S-stage profile, `sv39_translate_canonical_success_agrees`
  pairs a successful canonical TLB miss through `translateAddr`, including
  the physical address, PTE reads, and both TLB updates. The fill proof
  computes the modified Sail slot and preserves other slots and registers.
  `R_sv39_tlb_walk_fill` preserves the correspondence from occupied Sail
  slots to RocqVM entries. `sv39_translate_cached_success_agrees` covers
  permitted hits for matching entries selected by the Sail hash, for all
  three page sizes. It requires the same ASID or agreement of the G bit
  because Sail can inherit G from a nonleaf. RocqVM's set can retain an
  entry evicted by the Sail direct map.
- The fault composition covers noncanonical addresses and the covered
  canonical TLB-miss faults, comparing the exception code, virtual address
  and PTE reads. The TOR entry 0 RAM profile derives successful per-level
  PTE read evidence. The `_agrees_on_miss` theorems extend canonical success
  and fault composition to occupied slots that fail the full Sail match.
  `sail_sv39_related_tlb_misses_from_no_match` derives a Sail miss from
  `R_sv39_tlb` and absence of matching RocqVM entries, with the selected
  S-stage slot's global-bit compatibility hypothesis.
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
  miss preserves it. A selected slot can hit a different ASID even though
  its RocqVM witness misses when the slot inherited G from the walk and the
  leaf G is clear. The matching VPN comes from the same tag comparison used
  for 4 KiB, 2 MiB and 1 GiB pages.
- Q17q proves the generated S-stage flush's exact slot transformation and
  frames the PTE read projection. The all-address form preserves the
  occupied-slot relation for wildcard ASID, and for a selected ASID with
  compatible global bits. When a matching-ASID Sail slot inherited global
  status and its RocqVM leaf G is clear, the flush retains the Sail slot
  and removes every RocqVM witness for that slot.
- Q17r relates the invalidation tag for a specified canonical VA at all
  three page sizes. The corresponding-state relation survives the all-ASID
  form. With a specified ASID, the surviving selected witnesses need
  compatible global bits. For a matching tag and ASID, inherited G with
  leaf G clear can leave the Sail slot without any RocqVM witness.
- Q17s selects a shared cached witness from Sail's actual lookup and the
  TLB invariant, given global-bit or ASID compatibility. The permitted
  miss followed by an immediate identical query returns the same physical
  address on both sides. The second query issues no PTE read.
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
  selected VA must be canonical, and ASID-scoped flushes require compatible
  global bits for the selected witnesses. The actual instruction also
  witnesses divergence when inherited global status leaves an occupied
  Sail slot without a RocqVM witness. The privilege-denial theorem pairs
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
