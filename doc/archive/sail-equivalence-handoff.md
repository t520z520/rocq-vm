> **Historical snapshot at 8c32c5a.** For current commands, scope and work items, see the [contributor guide](../../CONTRIBUTING.md) and [proof status](../dev/sail-equivalence-status.md). Old session assignments and paths are inactive.

# Sail–RocqVM Equivalence: Multi-Agent Coordination & Handoff Runbook

## Where to start (2026-12-12)

Read the [two target statements](sail-equivalence-plan.md#5-target-theorems-instruction-boundary-macro-step-formulation)
before choosing work. Both general targets remain open. Use the
[proof roster](../../_CoqProject.proofs) for build membership. The
[status notes](sail-equivalence-status.md), older snapshots and dated
entries below record individual milestones and may describe superseded gaps.

| Question | Entry point | What remains to check |
|---|---|---|
| Which executions replay from reset? | [Register replay with actual ticks](../../proofs/SailEquiv/Replay/Registers/ScalarAccessExactBoardRegisterReplayFpMemory.v) | The schedule requires a per-round input predicate, a wait condition and tick agreement. Safety also takes a relaxed-round invariant. |
| Which cases satisfy the input predicate? | [Mixed matcher](../../proofs/SailEquiv/Replay/Composition/ScalarAccessExactBoardMixedObservedReplay.v) | Trace each disjunct of `scalar_exact_board_mixed_observed_with_fp_memory_input` to its premises. A union of matchers alone does not establish exhaustive coverage. |
| Which stores need cache evidence? | [Raw integer dispatch](../../proofs/SailEquiv/Sources/Integer/ScalarAccessBoardExactPmaSourceRawIntegerMemory.v) and [aligned store](../../proofs/SailEquiv/Sources/Integer/ScalarAccessBoardExactPmaSourceRawIntegerStoreDispatch.v) | Derive post-write coherence or compose the [cache repair schedule](../../proofs/SailEquiv/ExactPma/Composition/ScalarAccessBoardExactPmaCacheRepairableSchedule.v) where the target permits eviction. |
| What transfers to relaxed steps? | [Direct-to-relaxed bridge](../../proofs/SailEquiv/Boundary/Relaxed/DirectRelaxedSailBoundary.v) | Supply the direct match for arbitrary in-scope Sail steps. Track the reverse sequential direction separately. |
| Does this cover the extracted runner? | [Runner](../../src/Exec/Runner.v) and [machine](../../src/Machine/Virt.v) | Prove a multi-step refinement with explicit cache and clock observations. Production Flocq and the Sail FP instance have distinct proof obligations. |

For a new task record the parent theorem, the exact premise to remove,
the downstream check and the result. See section 4 for ownership and the
last dated entries for recent changes.

---

## 1. Environment & Non-Conflict Rules (Read First!)

- **Repo**: `/root/rocq-vm`
- **Single-file compiler**: `timeout 90s /tmp/opencode/rocq.sh <file.v>`
  - `.rocq.sh` sources `.direnv/flake-profile-a5d5b61aa8a61b7d9d765e1daf971a9a578f1cfa.rc` and runs `rocq c -Q src RocqVM -Q proofs RocqVMProofs`.
- **Hardware limits**: ~27 GiB RAM + 8 GiB swap, 12 cores.
   - During this handoff only the coordinator starts builds. Keep at most **2 concurrent `rocq c` processes**. Coordinate the two slots and pause single-file checks during the serial project build. The generated Sail environment can exceed a 3.5 GB virtual memory limit during import.
  - **NEVER** run `make -f Makefile.proofs` concurrently or with `-j > 1`.
  - For the current roster, concatenate `_CoqProject`, `_CoqProject.proofs`,
    and any targeted extra sources into one temporary project file at
    the repo root. Pass that file with `rocq makefile -f` to keep the
    generated dependency command within the shell argument limit.

### Source change authorization

On 2026-12-04 the user explicitly authorized changes to `src/` for the
current and subsequent Sail equivalence work. Record why each semantic
change is needed, the matching Runner change, and the checked results in
this runbook or the proof status document. Keep `src/` free of `Riscv.*`
imports. The zero-admit and coordinator-only build rules still apply.

### File Ownership & Locking Rules (Prevent Collisions)
1. **Parallel Main-Agent Sessions**: If two main-agent sessions run concurrently:
   - Each session **MUST** claim a `READY` row in Section 4 (`CLAIMED (<session-id>, <ISO-time>)`) before creating/editing its `.v` file, editing **only** its own row in Section 4.
   - Each session **MUST** run at most **1–2 `rocq c` processes**, coordinated within the workspace-wide two-process limit.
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
   - **USE** the prefix-extraction pattern in `proofs/SailEquiv/MulEquiv_DivComposition.v`
     (`div_ext_arms_prefix`) or `ScalarAccessFpLoadDecode.v`. Abstract the residual
     decoder tail before peeling the preceding arms. The disabled-FP suffix tactic in
     `ScalarAccessFpMemoryDisabledDecode.v` reduces guards and binds one arm at a time.
3. **Large monadic dispatchers (`Sail.doCSR`, `Sail.execute`)**:
   - **DO NOT** unfold `doCSR` globally at once.
   - **USE** the factored `sail_run_bind` pattern in `proofs/SailEquiv/CsrEquiv_PlainRw.v` and `CsrBodyMcountinhibit.v`: prove `check_CSR_result`, `read_CSR`, `write_CSR`, `rX_bits`, `wX_bits` separately, then compose via `sail_run_bind`.
4. **Register frame & `vm_compute` hygiene**:
   - Never run `vm_compute` on symbolic `ST.regstate` or RAM maps. Evaluate small ground projections first, then lift via `run_sail_sound` and `sail_run_deterministic`, or `register_lookup_set_other by reflexivity`.

---

## 3. Historical Progress Snapshot


- Exact labelled reset replay covers CSRRW/I for all sixteen PMP
  addresses and all six write/set/clear forms for pmpcfg0 and pmpcfg2.
  The last address carries the backing slot 16 guard, which the
  safe-trace schedule theorem derives from exact reset. Both exact
  reset replays include odd-address LH/LHU/SH within the CLINT window.
  The 2821-source roster passed. Both reset replays include base and
  compressed W4/W8 CLINT accesses that split into W1/W2 and fault on
  the first fragment. The ordered replay also covers W8 accesses with
  a rejected W4 device request, a denied first W4 PMP check anywhere in
  the CLINT window, or a denied second W4 PMP check. The second check
  can deny a store anywhere in that window. The ordered replay derives
  the backing slot 16 guard from safe traces or per-round certificates.

- Mixed reset replay accepts typed successful PMP CSR rounds,
  Machine unimplemented PMP CSR traps, and labelled MMIO rounds with
  slot 16 certificates. The checked aligned translated CLINT source
  proofs preserve the exact translation prefix, virtual fault address,
  and post-walk TLB. Supervisor and User Bare fetch have exact W4 and
  split-W2 slot 16 certificates. Actual Machine and Supervisor
  pending-interrupt handlers have exact clocked slot 16 certificates
  and a labelled MMIO matcher. Mixed replay now also admits typed
  Supervisor/User PMP denial and checked WFI entry, idle and wake
  rounds. The exact TOR schedule also proves slot 16 safety for every
  generated event and has an empty MMIO projection for all six rounds.
  The machine-timer waiting schedule gives the first wake after any
  finite number of quiet samples. See Q1070–Q1129.

- Exact labelled reset replay covers machine medeleg writes and guarded
  mideleg writes, including set/clear and immediate forms. The ordinary
  integer LOAD/STORE matcher now derives the served fetch from typed
  successful execution. The 1767-source proof roster passed. See
  Q916–Q921 for the checked statements and Q922 onward for follow-up work.

- Exact mixed replay includes aligned LR, SC and AMO retirement,
  plus the checked Sv39 atomic fault paths. Floating-point replay
  covers square roots, fused arithmetic, precision conversion,
  comparison and integer conversion. M-mode CSRRS reads of mscratch
  have a complete exact-round proof. See Q243–Q264 below.


- The exact mixed board includes compressed controls and hints, RV64M,
  LUI/AUIPC, raw Zba and certified Zbb/Zbs, early misaligned atomic
  traps, software traps, reachable MRET/SRET, SFENCE.VMA, and the checked
  floating-point moves, classification, sign injection and arithmetic.
  See Q222–Q242 below.


- The exact mixed replay now matches an admitted Sail schedule from reset
  to a silent source schedule and its relaxed-board lift. It includes
  base and compressed ALU, JAL/JALR, six conditional branches, the
  checked FENCE encodings, selected interrupts, fetch faults, WFI, and
  covered aligned data routes. See Q202–Q221 below.


- Q190–Q197 check actual fetch for every even PC under the exact
  PMA and coherence profile of the fixed 2 GiB board. Generated
  fetch-fault schedules preserve the exact boundary and replay in
  the relaxed board. Finite WFI idle and wake replay and successful
  aligned RAM load and store retirement carry the exact boundary.
  Admitted schedules mixing encoded base ALU rounds and fetch-fault
  rounds replay into relaxed board execution from reset. Q198 gives
  an actual initial ADDI round. Q199–Q200 add exact WFI entry and
  the aligned RAM LOAD PMP trap.

- The 838-source rebuild checks the fixed-board fetch result from
  reset reachability and reflects actual coherent source fetch back to
  the generated Sail fetch. Schedule replay derives WFI, interrupt, and
  fetch-fault rounds. It still takes successful active instruction
  coverage as a premise. The common dispatch checks base ALU, RV64M,
  conditional branches, JAL/JALR and LUI from raw encodings, and the
  certified compressed ALU writeback classes. See Q157–Q163.

- The 788-source rebuild checks the FMIN/FMAX evaluator repair and
  the four actual encoded Bare and Sv39 rounds without a separate
  ordered-comparison premise. The source change also reaches the Runner
  through its existing shared floating evaluator.

- The 788-source batch checks a unified actual RAM fetch route at
  even PCs with an empty source I-cache. It covers compressed and
  full-width fetches, including a split second half. It also checks
  the fetch aperture, trace-based Sail register frames, and early
  misaligned LR/SC instruction bodies.

- The 784-source batch starts the before-fetch proof from the
  reachable clock and MISA profile. WFI idle, WFI wake and M/S
  interrupts preserve that profile and the WFI boundary relation.
  The generated atomic translation-fault path and I2F decoder
  candidates have new checked composition lemmas.

- The 781-source batch has complete Bare and Sv39 actual
  fetch-to-retirement proofs for FCVT.S.D and FCVT.D.S. It also checks
  encoded Sv39 LR.W with a successful data TLB hit or page walk,
  including the four-byte read, sign-extended result and reservation.

- The 778-source batch checks actual Bare and Sv39 FCVT.W.S
  fetch, decode, rounding and clocked retirement. Both precision
  conversion directions have actual generated decoder proofs.
  Sv39 misaligned AMO.W/D now composes actual encoded fetch
  with the clocked access fault.

- The 774-source batch carries the clock and configured MISA
  profile from reset through covered board schedules and replay.
  Misaligned AMO.W/D has clocked trap handling from paired fetch
  and decode. The F2I decoder candidate proofs cover additional
  double-precision and RV64 destination guards.

- The 770-source batch checks actual encoded Sv39 SC.D rounds
  with a cached data translation for both reservation results.
  The integer-to-FP and precision-conversion bodies now derive
  the generated rounding selection and preserve full architectural
  state. Their board proofs compose retirement from paired fetch
  and decode. Both conversion families have checked source encodings.
  The source MISA reachability invariant supplies the generated MISA
  register and all nine configured extension bits. The clock proof
  establishes a concrete related state with mismatching clock
  increments and derives the matching gates under the reset profile.

- The 764-source batch covers both AMO.W and AMO.D Sv39 rounds for
  all nine operations. Either a successful data TLB hit or an actual
  page walk supplies the generated translation. The AMO decoder bridge
  also accepts raw words with the AMO opcode and a successful source decode.

- The 763-source batch checks actual encoded Sv39 AMO.D retirement
  for the nine standard operations, with either successful cached
  data translation or an actual page walk and TLB fill. Misaligned
  AMO.W/D has an actual early access-fault run and the matching
  labeled source step. F2I body execution derives generated
  rounding selection from source rounding resolution.

- The 759-source batch proves all nine AMO.W and AMO.D encodings
  through actual Bare RAM fetch, source BusAMO, generated memory
  update, and clocked retirement. SC.D prepared virtual write and
  execution now carry a separate post-translation state. FCVT.W.S
  has checked generated decoding for symbolic registers and rounding.

- The 752-source batch checks encoded FMIN/FMAX from Bare and Sv39
  RAM through retirement with the explicit ordered-input comparison
  witness. Both SC.D reservation outcomes have cached Sv39 data
  translation and clocked retirement from matching fetch. AMO.D
  has a complete actual Bare execution body, and AMO.W has actual
  RAM announcement, read, four-byte commit and generated execution.

- The 742-source batch checks actual Bare and Sv39 RAM-to-retirement
  rounds for the four FMV forms. Both AMO widths and all nine
  operations have generated symbolic decoding, and AMO.D has a
  composed generated RAM execution and matched-fetch clocked board
  interface. FMIN/FMAX has clocked advancement under the explicit
  ordered-input strict-comparison witness.

- The 733-source batch proves the paged LR.D round for either
  successful source data translation, with the actual generated TLB hit
  or walk and fill. LR/SC successful walks preserve the related direct
  cache and PTE-read trace. Both prepared paged SC.D reservation
  outcomes are checked. The AMO.W/D execution envelope covers all
  nine standard operations, and AMO.D has a concrete RAM announcement
  and old-value read. All four FMV forms now have generated decoders.
  The AMO source encoding and real board BusAMO route are checked, as are
  F2I body/writeback and the exceptional branches of FMIN/FMAX selection.

- The 717-source batch relates full generated LR/SC Sv39 TLB-hit
  translation to the exact source direct cache. Four FMV forms now
  have verified execution, source encoding and clocked retirement
  given matched fetch/decode. F2I source encodings cover both FP
  precisions and all four integer result formats. The generated
  min/max comparison order is checked outside the two-zero case.
  Encoded LR.D retires from actual aligned Sv39 RAM fetch and an
  exact successful cached data translation.

- The 707-source batch adds clocked FCLASS.S/D from actual Bare
  and Sv39 RAM, with symbolic register fields and exact classifier
  writeback. The prepared Sv39 LR.D body checks the actual generated
  virtual read, physical reservation and integer writeback given the
  successful address-translation and checked-RAM runs. The generated
  S-stage TLB-hit body handles LR and SC without page-table reads.

- The 700-source batch proves FMADD, FMSUB, FNMSUB and FNMADD
  in both precisions from actual Bare and Sv39 encodings through
  retirement. Compressed fetch now dispatches uniformly from the
  halfword-alignment premise to the appropriate W4 or W2 policy.
  The generated S-stage PTE permission theorem covers LR and SC.

- The 693-source batch completes symbolic SC.W Bare RAM retirement
  for both reservation results, including the exact low four-byte
  write from rs2 on a match. FEQ, FLT and FLE in both precisions
  now execute from actual encoded Bare and Sv39 RAM and preserve
  matching floating-point flags and integer writeback. Compressed
  RAM fetch has checked coherent-cache choices at both halfword
  positions, with the appropriate W4 or W2 Sail fetch.

- The 682-source batch proves FSQRT.S and FSQRT.D from actual
  Bare and Sv39 RAM fetch and symbolic decode through clocked
  retirement. The complete LR.W Bare round now includes an actual
  aligned W4 read, reservation installation and sign-extended
  writeback. SC.W has symbolic source and Sail decoding and an
  actual prepared reservation-miss body.

- The 667-source batch checks both SC.D decoders with arbitrary
  registers and aq/rl bits and derives the complete Bare RAM round
  for both reservation results from the encoded word. A matched
  fetch and actual decoder run now also yield complete clocked
  mcause and scause CSRRW board rounds.

- The 660-source batch proves the entire fixed SC.D Bare RAM
  round for either reservation outcome. The match path derives the
  generated announcement, checked W8 write, result zero, and exact
  RAM update. The miss path derives result one with unchanged RAM.
  Both clear the reservation. The LR.D round now accepts arbitrary
  register and ordering fields. Symbolic MCAUSE and SCAUSE writes
  now match actual Sail CSRRW execution in machine mode.

- The 651-source batch checks symbolic generated LR.D decoding and
  complete CSRRW, CSRRS and CSRRC Bare mscratch macros for all register
  indices. Aligned base fetch now handles independent source I-cache
  hit/read choices for the low and high halfwords in Bare and Sv39.
  MRET and SRET preserve the related reservation. SC.D success has a
  clocked board wrapper with the exact source RAM update and a premise
  for the corresponding generated execution.

- The 646-source batch closes the full Bare RAM-to-retirement
  board rounds for the fixed LR.D encoding and for the fixed SC.D
  encoding when the reservation misses. Both rounds derive execution
  from the RAM word, the common board profile, and the matching
  boundary state. They also relate the outgoing reservation.

- The 644-source batch adds full clocked Bare CSRRS and CSRRC retirement for
  mscratch with rd=x0/x1 and the matched-fetch form for arbitrary rd.
  The LR.D body now derives its generated default access information,
  zero-offset address, Bare checked RAM read and reservation write in
  sequence. The SC.D reservation-miss branch derives its actual
  permission-checked virtual write without changing RAM, returns one,
  and clears the reservation. Fixed SC.D's actual Bare RAM fetch and
  decoder run are checked separately.

- An incremental serial build passed with 635 registered proof sources.
  All six sign-injection encodings have complete Bare and Sv39
  RAM-to-retirement board theorems. FADD, FSUB, FMUL and FDIV in both
  precisions also have encoded board retirement through the actual
  decoder, with symbolic registers and rounding fields. The concrete LR.D word derives its actual Bare
  fetch and decode. Its aligned RAM policy derives the checked generated
  read from the source PMP and board PMA profile. Store-conditional has
  checked translated hit/miss paths and the actual generated virtual
  write, result writeback and reservation cancellation stages.

- An incremental serial build passed with 626 registered proof sources.
  Active M- and S-targeted interrupts preserve the reservation address
  for any generated macro under the checked board profile. The actual
  Sail decoder accepts the fixed LR.D word matching the source decoder.
  Generated LR access info and address setup reuse the related privilege
  and pointer-mask stages, and the configured memory triggers are inert.
  The generated symbolic decoder covers all six FSGNJ instructions.
  The aligned SC virtual write runs the actual one-fragment program
  for a supplied translated reservation outcome.

- An incremental serial build passed with 620 registered proof sources.
  The aligned Bare LR.D macro now relates the source RAM transaction,
  generated retirement, destination write, reservation address and
  full clocked boundary from matched fetch, decode and prepared execution.
  The virtual-read and execute stages derive reservation installation
  from the architectural state. Symbolic source LR.D encoding covers all
  register fields and ordering bits. Reachable source GVA is clear.

- An incremental serial build passed with 616 registered proof sources.
  The pre-fetch correspondence now uses the real board bus router.
  Active interrupts also have a reset-reachable wrapper for the
  MISA, MPV, SD and vector-mode premises. The aligned Bare
  mtimecmp[0] LOAD retires through the actual generated board macro,
  exact source MMIO projection and clock. Split base instruction
  fetches support a coherent hit or a RAM read independently per half.
  Zbb and Zbs operations and SLLI.UW have full clocked retirement from
  matching instruction fetch and generated decode certificates.

- An incremental serial build passed with 608 registered proof sources.
  The combined pre-fetch theorem covers WFI idle, WFI wake and active
  interrupt dispatch. It proves uniqueness of the labeled source and
  generated Sail rounds and preserves the saved WFI state and clocked
  board relation. Reachable source trap vectors have supported modes.
  The actual aligned Bare LR.D translated read reaches RAM through the
  generated PMA/PMP loop with all four ordering-bit combinations.

- An incremental serial build passed with 603 registered proof sources.
  Active interrupts targeting M or S have a checked generated board
  macro-step for all six supported lines. Every matching source macro
  and every generated macro under this board policy has the corresponding
  unique outcome and endpoint on its side. The selected trap cause and
  direct or vectored PC, empty source bus trace, and clocked boundary
  are preserved. Single- and double-precision add, subtract, multiply
  and divide also have full matched-fetch board retirement theorems.

- An incremental serial build passed with 591 registered proof sources.
  The actual generated machine handler, exact cause and direct/vectored
  target, and full hart/device/cache state now compose for every
  supported interrupt selected for machine mode. The source interrupt
  can arise from M-, S- or U-mode. The source schedule records the exact
  interrupt outcome, no bus transaction, and the clocked board relation.

- An incremental serial build passed with 587 registered proof sources.
  A selected machine-mode timer interrupt now has an actual generated
  trap-handler and clock round, with direct or vectored MTVEC, exact
  source outcome and empty bus trace, and the full related board state.
  The LR reserved-read request now has the actual board RAM effect and
  source route after the fetch/walk traffic. The LR-specific virtual
  permission and complete reservation/retirement composition remain open.

- An incremental serial build passed with 583 registered proof sources.
  The actual generated Sv39 enable check and SFENCE.VMA decoder are
  connected to the encoded x0,x0 round from RAM in both Bare and Sv39.
  The matched-fetch SFENCE.VMA macro now also supports arbitrary
  register selectors and filters the related direct TLB under the
  stated canonical-VA and privilege conditions. The Bare mtimecmp[0]
  virtual read now checks generated setup, PMP, PMA and CLINT data,
  with exact source routing and MMIO projection. The machine timer
  interrupt also has a checked actual generated handler run and full
  source/Sail trap-body hart relation.

- An incremental serial build passed with 577 registered proof sources.
  SRET now also fetches through separately translated halfwords, with
  separate physical addresses and both page-table prefixes. C.NOP now
  derives actual fetch from its RAM halfword at either PC position,
  with a separate aligned Sv39 board corollary.
  Coherent source I-cache hits are paired with the actual Sail halfword
  read and their own translation-only source trace, through actual RVC
  fetch at both PC positions and C.NOP retirement at PC congruent to two.
  The interrupt board
  connector derives actual dispatch, active-step short circuit, clock
  and source routing from a handler and final boundary certificate.
  The six FSGNJ encodings and actual F/D/FS guard are checked separately
  from the generated symbolic instruction-decoder prefix. The checked
  matched-fetch SFENCE.VMA x0,x0 macro executes the actual generated
  TLB flush and preserves the complete clocked board relation.

- An incremental serial build passed with 568 registered proof sources.
  It includes reachable source mstatus.SD consistency across direct
  and relaxed hart transitions and board routing, plus the reachable
  xRET CSR profile, matched C.NOP and the full FSGNJ.S/D board
  macros from matched fetch and generated decode, and the complete
  matched-fetch board macro for MRET and SRET. Both xRET instructions
  now derive that fetch from RAM in Bare mode, and SRET also does so
  through the direct Sv39 translation with exact PTE traffic. The actual
  generated interrupt dispatcher agrees with the selected source IRQ
  and its delegated target on the supported six-interrupt mask.

- An incremental serial build passed with 560 registered proof sources.
  It includes actual WFI idle and pending-interrupt wake rounds with
  the full clocked board relation on both paths, plus actual Bare
  and paged Zba macros from RAM instruction bytes.

- An incremental serial build passed with 557 registered proof sources.
  It includes WFI entry from reset and translated fetch, plus the
  actual generated decoder for every Zba register operation. It also checks
  the generated WFI wake decision against the source pending interrupts.

- An incremental serial build passed with 551 registered proof sources.
  It includes actual Bare WFI entry through the full clocked board
  boundary, a board macro for the seven Zba register operations from
  matched fetch, symbolic generated SH1ADD decode, and the actual
  generated MRET/SRET body certificates.

- An incremental serial build passed with 544 registered proof sources.
  It includes the full CSRRW mscratch board macros and exception-PC
  alignment at reachable source and related Sail boundaries.

- An incremental serial build passed with 541 registered proof sources.
  It includes exact replay of covered Sail schedules, FENCE.TSO, and
  the generated CSRRW mscratch body relation. It also checks Bare mtime
  from code bytes, the board WFI postlude, and silent source I-cache
  eviction before a board macro.

- An incremental serial build passed with 535 registered proof sources.
  It includes relaxed whole-board schedules, the reachable MISA flags,
  the full generated Bare mtime virtual read, and a WFI-entry macro
  from matched fetch and generated active-step runs. It also checks
  the JAL and JALR board macros, schedule determinism, and the complete
  mtime LOAD board macro from matched fetch.

- An incremental serial build passed with 522 registered proof sources.
  It includes translated W4 fetch protection traps, the six base branch
  conditions, generated Bare mtime address setup, and Sail schedule
  projection for chains of board macros.

- An incremental serial build passed with 519 registered proof sources.
  It includes actual FENCE rw,rw and the mtime W8 physical read with
  generated PMP and readable-aperture checks derived from board facts.

- An incremental serial build passed with 517 registered proof sources.
  It includes actual M/S fetch traps from a low or high Sv39 translation
  fault with the full board relation after the clock.

- An incremental serial build passed with 516 registered proof sources.
  It includes initialized ADDI and FENCE.I, plus a paired Bare CLINT mtime
  instruction under explicit generated access premises.

- An incremental serial build passed with 513 registered proof sources.
  It includes actual M/S fetch trap delivery, complete Bare-board
  protection-fault macros, and a Bare base integer retirement adapter.

- An incremental serial build passed with 503 registered proof sources.
  The compiled Runner refines any finite number of Sail-board rounds
  from identical DTB and RAM images. Compressed integer retirement
  uses the actual fetch, ExecuteAs dispatch and board clock at both
  word and halfword alignment.

- An incremental serial build passed with 490 registered proof sources.
  Direct translation is matched in both directions on the full board
  RAM aperture, with exact page-table reads, final cache and fault context.

- An incremental serial build passed with 489 registered proof sources.
  It includes direct source translation totality for the concrete RAM
  aperture, paged RV64M retirement, actual split fetch, reset plus
  board initialization, concrete mtime virtual and source access,
  and the top-level runner round under explicit route premises.

- An incremental serial build passed with 470 registered proof sources.
  It includes actual paged base integer retirement, low instruction
  translation faults, a fetch-trap wrapper, concrete CLINT mtime
  routing, and runner atomics and fence/WFI instruction rounds.

- An incremental serial build passed with 461 registered proof sources.
  It includes source-derived board translation faults, checked scalar
  virtual fault bodies, finite paired board schedules, runner split
  STORE and actual misaligned LOAD/STORE rounds, and a general direct
  hart-to-relaxed hart macro inclusion.

- An incremental serial build passed with 450 registered proof sources.
  It includes actual board PTE checks, source-derived paged aligned
  LOAD/STORE, a reusable LOAD boundary relation, checked source fault
  walk classification, and runner misaligned range LOAD.

- An incremental serial build passed with 439 registered proof sources.
  It includes Bare STORE, direct-cache selection of generated paging
  and fetch, preservation of scalar board controls and software-held
  mip bits, plus actual runner system rounds and repeated drains.

- An incremental serial build passed with 431 registered proof sources.
  It includes actual source board schedules for successful paged
  aligned LOAD/STORE, Bare fetch plus data translation for aligned
  LOAD, the reachable source profile, and runner legacy LOAD/STORE
  instruction refinement.

- An incremental serial build passed with 423 registered proof sources.
  It includes actual board paged fetch-to-STORE, device correspondence
  after the successful LOAD and STORE clocks, concrete runner read
  routing, and executable legacy scalar loads.

- An incremental serial build passed with 418 registered proof sources.
  It includes the actual board's pointwise data PMA and interrupt inputs,
  paged fetch-to-LOAD composition, Bare board fetch, and preservation of
  the direct cache across generated reset and S-stage flush.

- An incremental serial build passed with 408 registered proof sources.
  It includes exact direct-cache lookup and preservation, Bare and
  selected Sv39 fault paths on the scalar board, the runner's Sv39
  translation and fetch, and local runner refinement for ordinary
  integer instructions and fetch faults.

- An incremental serial build passed with 397 registered proof sources.
  It includes actual board IRQ materialization, source RAM PMA on the
  concrete board, W4-derived halfword permissions for the JSON platform,
  and runner refinement for RAM requests and the waiting/IRQ boundaries.

- An incremental serial build passed with 391 registered proof sources.
  It includes frame-derived aligned step macros and no-IRQ dispatch,
  boot PMA correspondence, paired virtual PMA denials, and exact
  preservation of both directions of the slot-indexed TLB relation.

- An incremental serial build passed with 383 registered proof sources.
  It includes paired cross-page STORE high-translation failure after
  committing the low bytes, PMA access fault priority under each effective
  privilege, and scalar counter gates derived from the register frame.
  Checked Sv39 misses expose the unchanged non-TLB registers.

- An incremental serial build passed with 380 registered proof sources.
  It includes exact direct Sv39 miss fills, paired single- and two-page
  misaligned RAM effects through the source scalar entry points, the
  cross-page LOAD high translation failure, and aligned virtual load and
  store protection failures at the initial physical address.

- An incremental serial build passed with 374 registered proof sources.
  The actual Sv39 load and store walk-fault macros preserve full `R_hart`
  for delegated S and all nondelegated M deliveries under the corresponding
  cycle filter. Matching source and Sail TLB hits also yield the exact
  direct source translation without PTW reads.

- An incremental serial build passed with 373 registered proof sources.
  It includes actual Sv39 LOAD and STORE walk-fault macros, routed to
  the machine or delegated supervisor handler and then through the clock.
  With the matching cycle filter, delegated S traps and machine-origin
  M traps preserve full `R_hart`. Executable fetch PMA, alignment through
  translation, and the CLINT W4 MSIP write also passed.

- An incremental serial build passed with 366 registered proof sources.
  The aligned LOAD and STORE macros derive the data operation and preserve
  the full hart relation with corresponding cycle and retirement gates.
  Direct same-page word fetch derives the second half from the first
  translation. Canonical walk faults retain the generated exception
  context through the active scalar body, and CLINT MSIP[0] W4 dispatch
  matches the source observation.

- An incremental serial build passed with 360 registered proof sources.
  It includes checked Sv39 walk successes and faults on the scalar board,
  executable source PTW traces, a paired actual paged base fetch, and
  aligned virtual RAM loads. It also checks machine-origin trap `R_hart`
  under the cycle filter premise and CLINT `mtimecmp[0]` MMIO dispatch.

- An incremental serial build passed with 349 registered proof sources.
  It includes machine and delegated supervisor delivery of load and store
  faults through the clock, paired virtual translation failures and the
  one-fragment LOAD/STORE trap pipelines. The PTE adapter preserves the
  checked walk's trace in the scalar physical board. The actual CLINT
  dispatcher matches source 64-bit and 32-bit `mtime` reads.

- An incremental serial build passed with 341 registered proof sources.
  It includes actual Sail outcome observations, a paired STORE trap macro
  from fetch and handler runs, machine-mode delivery of store access and
  page faults, and a paired one-fragment paged LOAD PMP fault.

- An incremental serial build passed with 334 registered proof sources.
  It includes the full related paging profile from reachable state,
  a paired paged virtual store PMP trap with exact cause and fault
  address, and the synchronous trap macro's clocked postlude.

- An incremental serial build passed with 331 registered proof sources.
  It includes related scalar access setup, source aligned RAM access,
  reachable SATP and MSTATUS mode invariants, and a table-derived Sail
  store announcement fault at the first denied PMP chunk.

- An incremental serial build passed with 321 registered proof sources.
  It includes paired LOAD and STORE instruction macros with PC and
  integer register agreement, conditional full hart-state agreement
  after retirement, and composition of two virtual store fragments.

- An incremental serial build passed with 316 registered proof sources.
  It includes paired single-fragment virtual RAM loads and stores,
  two-fragment virtual RAM loads, generated integer LOAD/STORE through
  the active step, and the scalar-board retirement and clock postlude.

- An incremental serial build passed with 304 registered proof sources.
  It includes exact final RAM for one translated scalar store, the
  complete Sail announcement and data write loops, and the actual
  virtual load entry point for one fragment with the paging check.

- An incremental serial build passed with 294 registered proof sources.
  It checks the table-derived scalar PMP decisions, the reachable PMP
  address invariant, one translated scalar RAM load range, matched PMA
  denials, and uniqueness of Sail outcomes on a fixed finite schedule.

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

### Current verification batches

| Batch | Proof work | Owner | Status |
|---|---|---|---|
| Csw-Dec12 | Bare C.SW SIG retirement and reserved STORE | coordinator and GPT-6 Luna | INTEGRATED, three single-file checks passed |
| Audit-Dec12 | SIG geometry and first RVC FP route matcher | coordinator | INTEGRATED, both roster files rechecked individually |
| Q1109–Q1110 | Exact reset TOR event safety, mixed CLINT/RAM split loads, two-walk CLINT and RAM stores | Coordinator and proof agents | INTEGRATED, 2,503-file serial build passed |
| Q1111 | First pending WFI wake, reverse RAM/CLINT load, translated split-store rounds and TOR empty MMIO replay | Coordinator, `pmpcfg`, `clint`, `pmpaddr` | INTEGRATED for 14 checked files, remaining checks moved to Q1112 |
| Q1112 | WFI deadline, endpoint and budget, TOR composition, translated high-fragment classifications | Coordinator, `pmpaddr`, `clint`, `pmpcfg` | INTEGRATED for 11 checked files, remaining checks moved to Q1113 |
| Q1113 | WFI compare and endpoints, combined TOR replay, exact high-fragment access faults and mixed stores | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 14 checked files, remaining checks moved to Q1114 |
| Q1114 | WFI architectural endpoint, TOR mixed schedule and translated load/store source observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 8 checked files, remaining checks moved to Q1115 |
| Q1115 | WFI budget endpoints and next timer sample, TOR composition, translated load/store source observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 11 checked files, remaining checks moved to Q1116 |
| Q1116 | WFI budget and post-wake interrupt replay, TOR prefix composition and translated load/store cases | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 12 checked files, remaining checks moved to Q1117 |
| Q1117 | Post-wake interrupt selection and replay, abstract TOR composition, translated load/store observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 17 checked files, remaining checks moved to Q1118 |
| Q1118 | Actual post-wake trap, concrete TOR replay, typed SIG and ROM observations, translated CLINT stores | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 14 checked files, remaining checks moved to Q1119 |
| Q1119 | Comparator-driven machine and supervisor traps, concrete TOR certification, translated load and store branches | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 24 checked files, remaining checks moved to Q1120–Q1121 |
| Q1120 | Dual-timer priority, entry-to-trap composition, labelled safety, TOR suffix composition, translated ROM and store branches | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 20 checked files, remaining checks moved to Q1121 |
| Q1121 | Dual-timer and entry-to-trap composition, concrete TOR certificates, translated ROM and store branches | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 31 checked files, remaining checks moved to Q1122 |
| Q1122 | Forced Supervisor WFI trap replay, ordinary trap target, translated RAM range and split-store rounds | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 19 checked files |
| Q1123 | Selected interrupt certificates, per-prefix safety, and translated split-access replay | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 10 checked files |
| Q1124 | Dual-timer sampling, exact schedule splitting and determinism, and translated split-access replay | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 15 checked files |
| Q1125 | Prefix and MMIO schedule cuts, exact quiet dispatch, TOR trap observations, and translated ROM and CLINT paths | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 14 checked files |
| Q1126 | WFI rollover and forced trap endpoints, certified MMIO cuts, and translated RAM access faults | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 10 checked files |
| Q1127 | Matched MMIO cuts, sampled dispatch, TOR source endpoint, and translated RAM/ROM/SIG cases | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 13 checked files |
| Q1128 | Clock-aligned schedules, dual timer rollover interrupts, TOR trap CSRs, and actual split memory/device walks | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 10 checked files |
| Q1129 | Fixed-run replay, source safety transfer, translated read faults, and high SIG store geometry | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | INTEGRATED for 14 checked files |
| Q1130 | Clocked dispatch cases, reachable WFI trap inputs, TOR trap CSRs, and translated access replay | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 22 targeted proofs integrated and checked in the Q1131 full build. |
| Q1131 | Clocked observations and relaxed replay, combined TOR CSR projection, translated SIG and first-fragment protection | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 15 targeted proofs integrated. Serial build and audit passed. |
| Q1132 | Clocked cut, full-mask FENCE and fixed-run dispatch, and translated SIG faults | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 19 targeted proofs integrated. Serial build and audit passed. |
| Q1133 | Ordinary FENCE masks, relaxed safety, source trap CSRs, and translated load faults | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 13 targeted proofs integrated. Serial build and audit passed. |
| Q1134 | Actual FENCE masks, paired PMP trap CSRs, and translated memory/MMIO walks | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 14 targeted proofs integrated. Serial build and audit passed. |
| Q1135 | FENCE modes, register-sampled replay over extended labelled board cases, and translated access observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 20 targeted proofs integrated. Serial build and audit passed. |
| Q1136 | Register-sampled cuts, invariants and reset, paired TOR labels, translated load faults and SIG stores | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 19 targeted proofs integrated. Serial build and audit passed. |
| Q1137 | Register replay data, reset TOR, translated CLINT load faults and SIG store foundations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 10 proofs integrated. Serial checkpoint passed on 2,916 files and audited 930 touched sources. |
| Q1138 | Synchronized register replay, FENCE.I decoding, illegal base instructions and SIG store observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 15 proofs integrated. Serial checkpoint passed on 2,931 files and audited 945 touched sources. |
| Q1139 | Cold-reset replay, FENCE.I field variants, split-load protection and SIG device observations | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 25 proofs integrated. Serial checkpoint passed on 2,956 files and audited 970 touched sources. |
| Q1140 | Reserved-instruction replay, width-parametric split-load faults and translated SIG stores | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 22 proofs integrated. Serial checkpoint passed on 2,978 files and audited 992 touched sources. |
| Q1141 | Active exit-wait replay, concrete illegal-instruction runs and additional translated accesses | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 15 proofs integrated. Serial checkpoint passed on 2,993 files and audited 1,007 touched sources. |
| Q1142 | Active-exit register schedules, complete FENCE.I decoding and translated access cases | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 22 proofs integrated. Serial checkpoint passed on 3,015 files and audited 1,029 touched sources. |
| Q1143 | Result-dependent clock policy, synchronized safety, concrete custom CSR reset and translated SIG reads | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 18 proofs integrated. Serial checkpoint passed on 3,033 files and audited 1,047 touched sources. |
| Q1144 | Clock checks on actual rounds, forced WFI devices, reserved reset and translated accesses | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 19 proofs integrated. Serial checkpoint passed on 3,052 files and audited 1,066 touched sources. |
| Q1145 | Certified cold-reset replay, translated SIG platform transactions, and store PMA source | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 14 proofs integrated. Serial checkpoint passed on 3,066 files and audited 1,080 touched sources. |
| Q1146 | Cold-reset safety, actual CSR trap endpoints and translated SIG cases | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 8 proofs integrated. Serial checkpoint passed on 3,074 files and audited 1,088 touched sources. |
| Q1147 | Symbolic FENCE.I, full WFI trap boundary and translated protection cases | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | 14 proofs integrated. Serial checkpoint passed on 3,088 files and audited 1,102 touched sources. |
| Q1148 | FENCE.I replay, actual slot 16 schedules and translated SIG protection | Coordinator, `pmpaddr`, `pmpcfg`, `clint` | In targeted checking |
| Q1150 | Reset compressed-zero illegal trap and exact slot-16 safety composition | Coordinator | Cold-reset compressed-zero source and Sail rounds agree on the illegal-instruction label with unchanged RAM. The Sail round preserves slot 16 safety. |
| Q1149 | Exact translated SIG split-store first-denial address and passing prefix | translated_sig (2026-12-08T21:57:25Z) | INTEGRATED (single-file check passed) |
| Q1149 | Continue symbolic FENCE.I generated-decoder prefix through candidate 368 | `/root/fence_replay` | INTEGRATED (single-file check passed); candidate 369 is a vector decoder arm and needs a dedicated skip lemma |
| Q1151 | Prove reusable vector decoder opcode mismatch for FENCE.I words | `/root/fence_replay` | INTEGRATED (single-file check passed); standalone predicate exclusion is false without candidate guard constraints |
| Q1152 | Apply vector opcode rejection to generated FENCE.I decoder and extend prefix | `/root/fence_replay` | Prefix384, 400, 408, 416, and 432 single-file checks passed; 384/400 skip vector arms, 416 skips the Svinval gate, and 432 stops at next guard |
| Q1153 | Carry exact second-word SIG PMP denial address into translated source-store fault | translated_sig (2026-12-08T22:05:00Z) | INTEGRATED (single-file check passed; explicit access-range and misalignment premises) |
| Q1154 | Derive SIG range and virtual W8 misalignment facts from focused physical translation | translated_sig (2026-12-08T22:13:55Z) | INTEGRATED: `ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry.v` passes the 3.5 GB single-file check and is registered in `_CoqProject.proofs`; it proves a successful SIG aperture store stays within one virtual page. Translation alignment preservation is reused from `ScalarAccessTranslatedAlignment.v`. The attempted serial roster build stopped at `ScalarAccessBoardPagedBaseAlu.v` with OOM under the same memory cap, so no full-build pass is claimed. |

| Q1155 | Raw FENCE.I execution and translated scalar page ranges | Coordinator, `fence`, `audit` | Raw execution, active step, paired retirement after explicit fetches, translated single-page range characterization, and focused exact observed replay from source decode checked individually. |

| Q1156 | Raw FENCE.I slot-16 active and round certificates, cold-reset pairing | Coordinator, `audit`, `reset` | Active and full macro trace certificates checked. The exact cold-reset paired round derives both retirements and slot 16 guarantees from source decode of the first RAM word. |
| Q1157 | Separate exact-board FENCE retirement and endpoint proofs | Coordinator, `fence` | Focused retirement, board endpoint, matching-fetch provider, and combined observed replay from source decode passed individual checks. |
| Resumed exact-board replay | Generated software traps, C.ADDI, WFI wake, arbitrary ordinary FENCE, and the final cold-reset EBREAK CSRs | Coordinator, `csr3`, `reset3`, `upper3` | Targeted checking; mixed RAM/MMIO relaxed trace and concrete compute-to-EBREAK schedule already integrated. |
| Compressed floating-point memory dispatch | Total FLD/FLDSP and FSD/FSDSP matchers across singleton and split accesses | Coordinator, `high_load_translation`, `ram_ram_callback`, `audit` | INTEGRATED. Full compressed floating-point memory dispatcher and targeted mixed and reset replay checks passed. |

| Raw floating-point memory dispatch | Actual FLW, FLD, FSW, and FSD source replay, including the second page after a committed RAM write | Coordinator, Luna proof agents | INTEGRATED. Full raw floating-point memory dispatcher and targeted mixed and reset replay checks passed. |
| Raw integer split-store replay | Actual sampled STORE with a committed low RAM fragment, followed by translated high success or fault | Coordinator, Luna proof agents | High translation, PMP, and PMA faults, first-range faults, aligned RAM writes, and split RAM/RAM and RAM/SIG writes are integrated and replay checked. Remaining device routes in progress. |

### Earlier work queue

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
| `Q47` | `ScalarAccessPmpTable.v`, `PmpAddressPreservation.v`, `SailScalarPhysicalBusEmbed.v` | Derive scalar PMP address matches from related registers, keep address legality from reset, and lift the scan to the scalar board | Q46 | `INTEGRATED` |
| `Q48` | `ScalarAccessReadLoop.v`, `ScalarAccessReadPacking.v`, `ScalarAccessReadRam.v`, `ScalarAccessReadBytes.v`, `ScalarAccessCheckedRamRead.v`, `ScalarAccessReadRangeSource.v`, `ScalarAccessReadPmp.v`, `ScalarAccessTranslatedRamRead.v`, `ScalarAccessPmaRangeComposition.v` | Pair one translated scalar RAM load range, including checked physical data assembly and early PMA denial | Q42–Q47 | `INTEGRATED` |
| `Q49` | `ScheduledOutcomeUniqueness.v` | Lift Sail outcome label uniqueness to a fixed finite boundary schedule | Q34, SailStepObservation.v | `INTEGRATED` |
| `Q50` | `ScalarAccessTranslatedRamWrite.v` and its checked physical write and announce modules | Pair a successful translated scalar RAM store with source buffer drains and exact final RAM | Q42–Q48 | `INTEGRATED` |
| `Q51` | `ScalarAccessVirtualRead.v`, `ScalarAccessReadRangeSource.v` | Run the actual virtual read with one fragment and support source range composition in translation and data order | Q48, Q50 | `INTEGRATED` |
| `Q52` | `ScalarAccessVirtualRamLoad.v`, `ScalarAccessVirtualRamStore.v`, `ScalarAccessVirtualRamReadSplit.v` | Pair virtual entry points, RAM effects and byte results for single-fragment loads and stores and successful two-fragment loads | Q51 | `INTEGRATED` |
| `Q53` | `ScalarAccessVirtualEntry.v`, `ScalarAccessExecuteLoad.v`, `ScalarAccessExecuteStore.v`, `ScalarAccessActiveLoad.v`, `ScalarAccessActiveStore.v`, `ScalarAccessRetiredMacro.v` | Reuse actual generated address and execution runs through active dispatch and retirement on the scalar board | Q52 | `INTEGRATED` |
| `Q54` | `ScalarAccessLoadMacro.v`, `ScalarAccessStoreMacro.v`, `ScalarAccessRetiredState.v` | Pair successful source and generated instruction macros and transport the full related body state through retirement | Q53 | `INTEGRATED` |
| `Q55` | `ScalarAccessVirtualRamStoreSplit.v`, `ScalarAccessWritePmpFault.v` | Compose two virtual store fragments and return the first denied physical PMP chunk during announcement | Q50, Q52 | `INTEGRATED` |
| `Q56` | `ScalarAccessAddressing.v`, `ScalarAccessPaging.v`, `ScalarAccessSetup.v`, `SatpModePreservation.v`, `ScalarMstatusModePreservation.v`, `ScalarAccessLoadState.v`, `ScalarAccessAlignedSource.v` | Derive scalar address setup from related registers and prove full integer-write and reachable SATP invariants | Q47, Q54 | `INTEGRATED` |
| `Q57` | `ScalarAccessWritePmpDeniedRun.v`, `ScalarAccessPmpRangeFault.v`, `ScalarAccessFaultAddress.v` | Derive the first denied PMP chunk from related registers and compute the reported paged fault address | Q55, Q56 | `INTEGRATED` |
| `Q58` | `ScalarPagingProfilePreservation.v`, `ScalarAccessVirtualStorePmpFault.v`, `ScalarAccessTrappedMacro.v` | Derive the paging profile from reset, pair the virtual PMP store trap, and close the generated trap postlude | Q56, Q57 | `INTEGRATED` |
| `Q59` | `ScalarAccessMacroObservation.v`, `ScalarAccessStoreTrapMacro.v` | Observe actual Sail active outcomes and pair a source STORE fault macro with the generated handler and clock | Q54, Q58 | `INTEGRATED` |
| `Q60` | `ScalarAccessTrapHandler.v` | Execute machine delivery of store access and page faults with matching trap CSRs, privilege and target PC | Q56, Q58 | `INTEGRATED` |
| `Q61` | `ScalarAccessReadPmpFault.v`, `ScalarAccessPmpLoadRangeFault.v`, `ScalarAccessVirtualLoadPmpFault.v`, `ScalarAccessReadRangeFaultSource.v` | Pair the first denied PMP read with the source allowed-prefix RAM transactions and the generated paged load fault | Q57, Q59 | `INTEGRATED` |
| `Q62` | `ScalarAccessLoadTrapMacro.v`, `ScalarAccessMachineTrapMacro.v`, `ScalarAccessSupervisorTrap.v`, `ScalarAccessSupervisorTrapMacro.v` | Pair the source LOAD fault macro and execute M- or S-target load/store access and page-fault handlers through the clock | Q59, Q60 | `INTEGRATED` |
| `Q63` | `ScalarAccessVirtualTranslationFault.v`, `SailScalarPhysicalBusEmbed.v`, `ScalarAccessReadRangeFaultPartition.v` | Execute one-fragment translation faults through both scalar entry points, embed checked PTE reads in the scalar board, and derive the successful prefix before a PMP read denial | Q61 | `INTEGRATED` |
| `Q64` | `ScalarAccessClintObservation.v`, `ScalarAccessClintWordObservation.v` | Match the real CLINT `mtime` MMIO dispatch for the full timer and both 32-bit halves with the source board read observations | Q13, Q43 | `INTEGRATED` |
| `Q65` | `Sv39EquivPteBusTrace.v`, `ScalarAccessSv39PageFault.v`, `ScalarAccessSv39Success.v` | Execute projected PTW reads on source RAM, pair canonical walk faults through the virtual access, and preserve the hart and TLB relation after checked fills | Q63 | `INTEGRATED` |
| `Q66` | `ScalarAccessMachineTrapState.v`, `ScalarAccessPointerMask.v`, `ScalarAccessVirtualLoadPmpFaultAuto.v`, `ScalarAccessAlignedRange.v`, `ScalarAccessAlignedVirtualLoad.v` | Preserve full hart state for machine-origin machine traps under the clock filter premise, compute zero pointer masking from CSR fields, and derive aligned and denied-prefix source accesses | Q61, Q62, Q65 | `INTEGRATED` |
| `Q67` | `ScalarAccessPagedFetch.v` | Pair source halfword and generated word fetches with the same instruction bytes and real PTW plus RAM bus effects | Q65 | `INTEGRATED` |
| `Q68` | `ScalarAccessClintCompareObservation.v`, `ScalarAccessClintCompareWrite.v` | Match actual W8 CLINT `mtimecmp[0]` reads and writes with source state and MMIO transactions | Q64 | `INTEGRATED` |
| `Q69` | `ScalarAccessSetupPmm.v`, `ScalarAccessAlignedLoadMacro.v`, `ScalarAccessAlignedVirtualStore.v`, `ScalarAccessAlignedStoreMacro.v` | Execute address setup and the paired aligned RAM LOAD and STORE macros, including the source drain and complete hart relation under matching clock gates | Q62, Q66, Q67 | `INTEGRATED` |
| `Q70` | `ScalarAccessPagedFetchDirect.v` | Derive the high-half hit from the selected low-half direct translation and construct actual paged word fetch from executable PMA and PMP | Q65, Q67 | `INTEGRATED` |
| `Q71` | `Sv39EquivTranslateFault.v`, `ScalarAccessSv39PageFault.v`, `ScalarAccessExecuteLoad.v`, `ScalarAccessExecuteStore.v`, `ScalarAccessActiveLoad.v`, `ScalarAccessActiveStore.v` | Retain the exact walk fault context and its generated offset update through active LOAD and STORE | Q65, Q69 | `INTEGRATED` |
| `Q72` | `ScalarAccessClintMsipObservation.v` | Match the real CLINT MSIP[0] W4 read against the source CLINT bus and board observation | Q64, Q68 | `INTEGRATED` |
| `Q73` | `ScalarAccessSupervisorTrapState.v`, `ScalarAccessRoutedTrapMacro.v`, `ScalarAccessSv39LoadTrapMacro.v`, `ScalarAccessSv39StoreTrapMacro.v` | Route checked canonical walk faults through the actual scalar instruction and selected trap handler and preserve the clocked architectural state under the stated filter premises | Q62, Q65, Q71 | `INTEGRATED` |
| `Q74` | `ScalarFetchPma.v`, `ScalarAccessTranslatedAlignment.v` | Derive the fetch PMA selection from source execute permission and preserve scalar alignment through successful source translation | Q67, Q70 | `INTEGRATED` |
| `Q75` | `ScalarAccessClintMsipWrite.v` | Pair the real W4 MSIP write with the source updated CLINT state and board observation | Q68, Q72 | `INTEGRATED` |
| `Q76` | `EcallEbreakEquiv.v`, `ScalarAccessMachineTrapState.v`, `ScalarAccessSv39DirectHit.v` | Preserve full hart state for traps routed to M from any source privilege and pair the actual cached translation with the exact source direct hit | Q65, Q73 | `INTEGRATED` |
| `Q77` | `ScalarAccessMisalignedRam.v`, `ScalarAccessVirtualReadSplitFault.v`, `ScalarAccessVirtualRamReadSplitFault.v` | Pair source misaligned scalar effects, retaining the two-fragment order and the low read and TLB update before a high translation fault | Q63, Q65, Q69 | `INTEGRATED` |
| `Q78` | `ScalarAccessAlignedPmpDenial.v`, `ScalarAccessAlignedVirtualPmpFault.v`, `ScalarAccessSv39DirectMiss.v` | Pair aligned virtual accesses that fail PMP at the first address and execute exact source direct fills for checked Sail misses | Q65, Q70, Q76 | `INTEGRATED` |
| `Q79` | `ScalarAccessVirtualRamStoreSplitFault.v`, `ScalarAccessCounterGates.v`, `ScalarAccessPmaDenial.v` | Preserve committed low bytes before a cross-page STORE fault, derive counter gates from the frame, and execute PMA denial with PMP priority | Q69, Q77, Q78 | `INTEGRATED` |
| `Q80` | `ScalarAccessAlignedLoadFrameMacro.v`, `ScalarAccessAlignedStoreFrameMacro.v` | Derive the aligned macro body relation, next PC, retirement gate and cycle gate from the checked register frame | Q69, Q79 | `INTEGRATED` |
| `Q81` | `ScalarAccessNoIrqDispatch.v`, `ScalarAccessSampledNoIrq.v`, `ScalarAccessBootPma.v` | Derive actual no-IRQ dispatch from matching sampled interrupt registers and establish PMA correspondence for the configured boot board | Q74, Q80 | `INTEGRATED` |
| `Q82` | `ScalarAccessDirectTlbFill.v`, `ScalarAccessSv39Success.v`, `ScalarAccessSv39DirectMiss.v`, `ScalarAccessVirtualPmaDenial.v`, `ScalarAccessPmpSubrange.v` | Preserve both directions of the direct slot relation across an actual Sv39 miss, pair aligned virtual PMA denials, and derive PMP subrange permission | Q78, Q79 | `INTEGRATED` |
| `Q83` | `ScalarAccessFetchHalfPermissions.v`, `ScalarAccessBoardRamPma.v`, `ScalarAccessUpdateMip.v` | Derive both fetch halfwords from word permission on the configured platform, specialize RAM PMA to the actual board, and derive actual sampled IRQ inputs from related board devices | Q81, Q82 | `INTEGRATED` |
| `Q84` | `RunnerSystemSchedule.v`, `RunnerRamSound.v`, `RunnerHartInterruptSound.v` | Refine runner rounds to machine small-step schedules given the hart and DMA simulations, prove the fast RAM operations, and discharge selected hart boundaries | Q81 | `INTEGRATED` |
| `Q85` | `ScalarAccessDirectTlbLookup.v`, `ScalarAccessDirectTranslationCache.v`, `ScalarAccessDirectTranslationFault.v`, `ScalarAccessBareTranslation.v`, `ScalarAccessBoardFetchPermissions.v` | Establish exact slot-based selection, preserve the cache across successful Sv39 translation, match Bare and selected fault paths, and prove concrete board fetch permissions | Q82, Q83 | `INTEGRATED` |
| `Q86` | `RunnerSv39WalkSound.v`, `RunnerTranslationSound.v`, `RunnerFetchSound.v`, `RunnerICacheFrame.v`, `RunnerHartFetchFaultSound.v`, `RunnerIntegerStepSound.v` | Refine executable paging and fetch given bus routing, and construct exact source schedules for fetch faults and representative integer instruction families | Q84 | `INTEGRATED` |
| `Q87` | `ScalarAccessDataPmaAccess.v`, `ScalarAccessBoardDataPma.v`, `ScalarAccessBoardScalarSetup.v`, `ScalarAccessBoardAlignedLoad.v`, `ScalarAccessBoardAlignedStore.v` | Use actual board interrupt inputs and pointwise PMA checks in the aligned LOAD and STORE macros | Q80, Q83, Q85 | `INTEGRATED` |
| `Q88` | `ScalarAccessBoardPagedFetch.v`, `ScalarAccessBoardBareFetch.v`, `ScalarAccessBoardPagedAlignedLoad.v`, `ScalarAccessDirectTlbFlush.v`, `ScalarAccessActualResetCache.v` | Compose board fetch and aligned LOAD, and preserve the direct cache through actual reset and S-stage flush | Q85, Q87 | `INTEGRATED` |
| `Q89` | `ScalarAccessBoardPostlude.v`, `ScalarAccessBoardPagedAlignedStore.v` | Compose real-board fetch through aligned STORE and preserve the CLINT and interrupt generator relation after successful LOAD and STORE | Q87, Q88 | `INTEGRATED` |
| `Q90` | `RunnerRamRouteSound.v`, `RunnerSailBoardBusSound.v`, `RunnerLoadChunksSound.v` | Simulate concrete runner read routes and the legacy scalar data load, including buffered RAM forwarding | Q84, Q86 | `INTEGRATED` |
| `Q91` | `ScalarAccessSourceBoardMacro.v`, `ScalarAccessBoardRamRoute.v`, `ScalarAccessSourceRamTrace.v`, `ScalarAccessBoardReachableProfile.v`, `ScalarAccessBoardBareAlignedLoad.v` | Realize paired RAM macros as actual one-hart board steps and a CLINT tick, derive the reachable source profile, and execute aligned LOAD with Bare fetch and data translation | Q87, Q88, Q89 | `INTEGRATED` |
| `Q92` | `RunnerHartLoadSound.v`, `RunnerStoreChunksSound.v`, `RunnerHartStoreSound.v` | Compose executable fetch with the legacy LOAD and STORE paths, preserving fault results and the final RAM/store-buffer state | Q86, Q90 | `INTEGRATED` |
| `Q93` | `ScalarAccessDirectTranslationSuccess.v`, `ScalarAccessBoardPagedFetchCache.v`, `ScalarAccessBoardCachePostlude.v`, `ScalarAccessBoardControls.v`, `ScalarAccessBoardSoftwareMip.v`, `ScalarAccessBoardBareAlignedStore.v` | Use the direct cache to choose the checked translation and fetch, construct Bare STORE internally, and preserve the cache, controls and software mip across retirement | Q85, Q89, Q91 | `INTEGRATED` |
| `Q94` | `RunnerHartDrainSound.v`, `RunnerSailCoveredRounds.v` | Check executable RAM drains and compose the covered hart paths to actual system rounds with matching CLINT ticks | Q90, Q92 | `INTEGRATED` |
| `Q95` | `ScalarAccessBoardPteRead.v`, `ScalarAccessSourceWalk.v`, `ScalarAccessSourceTranslation.v`, `ScalarAccessBoardSourceWalk.v`, `ScalarAccessBoardTranslationProfile.v`, `ScalarAccessBoardPagedLoadFromSource.v`, `ScalarAccessBoardPagedStoreFromSource.v`, `ScalarAccessBoardBoundary.v` | Construct generated paging and aligned LOAD/STORE from source translations and RAM traces and recover the LOAD boundary relation | Q91, Q93 | `INTEGRATED` |
| `Q96` | `ScalarAccessBoardPteDenied.v`, `ScalarAccessSourceFaultWalk.v`, `RunnerScalarReadRangesSound.v` | Check concrete PTE denials, classify source walk faults under the paired leaf and denial premises, and refine executable misaligned LOAD | Q85, Q90, Q95 | `INTEGRATED` |
| `Q97` | `ScalarAccessSourceTranslationFault.v`, `ScalarAccessSourceVirtualFault.v`, `ScalarAccessBoardSourceFaultDenial.v`, `ScalarAccessBoardSourceTranslationFault.v` | Derive actual translation and scalar virtual faults, match fault fields and PTE reads, and resolve the full-aperture board PMA premise | Q85, Q95, Q96 | `INTEGRATED` |
| `Q98` | `ScalarAccessBoardBoundaryComposition.v`, `RunnerScalarWriteRangesSound.v`, `RunnerSailRangeRounds.v` | Compose finite paired board schedules and refine executable misaligned writes and whole runner rounds | Q94–Q96 | `INTEGRATED` |
| `Q99` | `DirectRelaxedFetch.v`, `DirectRelaxedScalar.v`, `DirectRelaxedHartStep.v`, `DirectRelaxedMacro.v` | Simulate every direct hart rule and macro in the relaxed model, with the exact source endpoint after an internal TLB eviction | Q93, Q95–Q98 | `INTEGRATED` |
| `Q100` | `ScalarAccessBoardPagedFetchFromSource.v`, `ScalarAccessBoardPagedBaseAlu.v`, `ScalarAccessBoardLowFetchFault.v`, `ScalarAccessBoardFetchTrap.v` | Run source-derived paged fetch and base integer retirement, and connect low fetch faults to the active step and the checked exception postlude | Q95, Q97, Q98 | `INTEGRATED` |
| `Q101` | `RunnerFenceWfiSound.v`, `RunnerAtomicStepSound.v` | Refine actual runner fence, WFI, and atomic rounds including architectural failures and a CLINT tick | Q94, Q98 | `INTEGRATED` |
| `Q102` | `DirectRelaxedSailBoundary.v`, `ScalarAccessDeviceLoadMacro.v`, `ScalarAccessBoardClintLoadRoute.v` | Lift checked Sail/direct macro matches to relaxed executions and supply device LOAD composition and the exact source mtime route | Q90, Q98, Q99 | `INTEGRATED` |
| `Q103` | `ScalarAccessBoardPagedIntWrite.v`, `ScalarAccessBoardPagedMul.v`, `ScalarAccessBoardPagedDiv.v`, `ScalarAccessBoardPagedBaseAlu.v` | Check paged integer writeback with actual M-dependent decode and share the boundary proof across base, multiply and divide families | Q100 | `INTEGRATED` |
| `Q104` | `ScalarAccessFetchHalfPhysical.v`, `ScalarAccessHalfwordFetch.v`, `ScalarAccessBoardHalfFetchFromSource.v`, `ScalarAccessBoardHighFetchFault.v`, `ScalarAccessBoardSplitFetch.v`, `ScalarAccessBoardFetchFaultMacro.v` | Check both physical halves of word fetch and preserve the low TLB state when the high translation faults | Q97, Q100 | `INTEGRATED` |
| `Q105` | `RunnerCsrStepSound.v`, `RunnerSyncTrapStepSound.v`, `RunnerFpComputeSound.v`, `RunnerFpMemorySound.v`, `RunnerSailDispatcher.v` | Cover CSR, synchronous traps, xRET and F/D, then dispatch every runner opcode and schedule branch with the exact cache and route premises | Q94, Q101 | `INTEGRATED` |
| `Q106` | `ScalarAccessBoardClintCheckedRead.v`, `ScalarAccessBoardClintMacroSchedule.v`, `ScalarAccessBoardBareMtimeLoadMacro.v`, `ScalarAccessBoardInitialBoundary.v`, `ScalarAccessSourceTranslationTotal.v` | Check the mtime virtual path and source scheduling, construct the initial related board boundary, and derive executable source translations from RAM alone | Q95, Q97, Q102 | `INTEGRATED` |
| `Q107` | `ScalarAccessBoardTranslationTotal.v` | Construct translations from related states and reflect all generated runs at the full aperture, preserving the exact PTE read trace | Q95, Q97, Q106 | `INTEGRATED` |
| `Q108` | `RunnerSailAllBusSound.v`, `RunnerSailReducedCoverage.v`, `RunnerSailStoreBufferInvariant.v`, `RunnerSailEmptyICache.v` | Prove complete finite Runner execution from shared images on the concrete Sail board | Q105 | `INTEGRATED` |
| `Q109` | `ScalarAccessFetchDataFrame.v`, `ScalarAccessBoardIntWrite.v`, `ScalarAccessFetchRvc.v`, `ScalarAccessActiveRvc.v`, `ScalarAccessFetchWordProtection.v`, `ScalarAccessFetchAlignedRvc.v`, `ScalarAccessBoardRvcIntWrite.v` | Share writeback across fetch profiles and match actual compressed retirement including symbolic C.ADDI, both fetch alignments and PMP selection | Q103, Q104, Q107 | `INTEGRATED` |
| `Q110` | `ScalarAccessBoardInitialBare.v`, `ScalarAccessBoardBareMtimeGeneratedRead.v` | Discharge reset fetch geometry and counter-filter fields, and derive the generated mtime PMA check from the configured table | Q106 | `INTEGRATED` |
| `Q111` | `ScalarAccessOrdinaryTrapHandler.v`, `ScalarAccessOrdinaryTrapState.v`, `ScalarAccessBoardFetchTrapRelated.v`, `ScalarAccessOrdinaryTrapBoardFrame.v`, `ScalarAccessBoardFaultBoundary.v`, `ScalarAccessFetchExceptionContext.v` | Run generated ordinary address exception delivery and clock at a matching fetch-fault boundary, recovering the full board relation | Q104, Q107, Q109 | `INTEGRATED` |
| `Q112` | `ScalarAccessFetchProtectionFault.v`, `ScalarAccessFetchPmpFault.v`, `ScalarAccessBoardFetchProtectionFault.v`, `ScalarAccessBoardBareIntWrite.v` | Establish actual complete Bare instruction-access-fault macros and successful Bare base integer retirement | Q109, Q111 | `INTEGRATED` |
| `Q113` | `ScalarAccessBoardFenceI.v`, `ScalarAccessBoardInitialBareInt.v`, `ScalarAccessBoardBareMtimeMacro.v` | Check actual instruction-fence retirement, the first reset ADDI, and the paired mtime LOAD and board schedule under checked access premises | Q109, Q110, Q112 | `INTEGRATED` |
| `Q114` | `ScalarAccessBoardTranslationFetchTrap.v` and its Sv39 fault dependencies | Derive the exact generated address exception context and real board macro for the low and high Sv39 translation fault paths | Q107, Q111 | `INTEGRATED` |
| `Q115` | `ScalarAccessBoardFenceRw.v`, `ScalarAccessBoardBareMtimeReadable.v` | Check actual read/write fence retirement and derive concrete mtime PMP and MMIO readability checks | Q113, Q114 | `INTEGRATED` |
| `Q170` | `ScalarAccessBoardAlignedStoreTranslationTrap.v`, `ScalarAccessBoardDispatchStoreTranslationFault.v`, `ScalarAccessAlignedStorePmpRun.v`, `ScalarAccessBoardAlignedStorePmpTrap.v`, `ScalarAccessBoardDispatchStorePmpFault.v`, `ScalarAccessBoardDispatchEcall.v` | Match reset-reachable raw STORE translation/PMP faults and ECALL through the clocked board relation | Q166–Q169 | `INTEGRATED` |
| `Q171` | `ScalarAccessRvcControlDecode.v`, `ScalarAccessBoardRvcControlMacro.v`, `ScalarAccessBoardDispatchRvcControl.v`, `ScalarAccessBoardDispatchRvcControlCoverage.v` | Add C.J, C.BEQZ and C.BNEZ from paired raw fetch to covered-program replay | Q162–Q169 | `INTEGRATED` |
| `Q172` | `ScalarAccessBoardExactPmaAperture.v`, `ScalarAccessBoardCoveredAlignedStore.v`, `ScalarAccessBoardCoveredAlignedLoad.v` | Check exact PMA traps at the unrouted UART and classify aligned RAM and fault routes for covered replay | Q169–Q171 | `INTEGRATED` |
| `Q173` | `ScalarAccessBoardExactPmaAddresses.v`, `ScalarAccessBoardExactPmaFault.v` | Match scalar PMA lookup and physical access denial for every 64-bit address | Q169 | `INTEGRATED` |
| `Q174` | `ScalarAccessRvcIndirectJumpDecode.v`, `ScalarAccessBoardDispatchRvcIndirectJump.v` | Pair both compressed indirect jumps and add them to replay | Q171 | `INTEGRATED` |
| `Q175` | `ScalarAccessBoardDispatchZba.v` | Match raw Zba register encodings through clocked board dispatch | Q121, Q171 | `INTEGRATED` |
| `Q176` | `ScalarAccessBoardDispatchRvcEbreak.v` | Route raw C.EBREAK through the reachable clocked exception board round | Q166, Q171, Q174 | `INTEGRATED` |
| `Q177` | `ScalarAccessBoardMtimeRawFetch.v`, `ScalarAccessBoardDispatchMtime.v`, `ScalarAccessBoardDispatchMtimecmp.v` | Match raw W8 LOAD from CLINT mtime or mtimecmp[0] after paired fetch | Q160, Q168 | `INTEGRATED` |
| `Q178` | `ScalarAccessBoardExactPmaVirtualFault.v` | Match aligned source and generated virtual PMA faults after successful Bare or Sv39 translation | Q173 | `INTEGRATED` |
| `Q179` | `ScalarAccessBoardExactPmaResetFrames.v` | Relate exact PMA reset and preserve the installed table along framed generated macros | Q169, Q173 | `INTEGRATED` |
| `Q180` | `ScalarAccessBoardExactPmaFetch.v` | Reflect exact source fetch PMA denial and compose actual generated fetch-byte faults | Q173, Q178–Q179 | `INTEGRATED` |
| `Q181` | `ScalarAccessBoardExactPmaTranslation.v`, `ScalarAccessBoardExactPmaTranslationReflect.v` | Pair both directions of actual Bare and Sv39 translation with the exact PMA table | Q179–Q180 | `INTEGRATED` |
| `Q182` | `ScalarAccessBoardExactPmaAlignedFetch.v`, `ScalarAccessBoardExactPmaLowFetchFault.v`, `ScalarAccessBoardExactPmaWordFetchTotal.v` | Compose successful word-aligned fetches and translation/protection faults with the exact-table translation | Q180–Q181 | `INTEGRATED` |
| `Q183` | `ScalarAccessBoardDispatchFpSign.v`, `ScalarAccessBoardDispatchFpMove.v` | Add all six FSGNJ-family forms and four FMV forms to raw clocked board dispatch | Q175, Q177 | `INTEGRATED` |
| `Q184` | `ScalarAccessBoardExactPmaHalfFetch.v`, `ScalarAccessBoardExactPmaSplitFetch.v` | Match exact-table RAM halfword fetch and successful split base fetch | Q181–Q182 | `INTEGRATED` |
| `Q185` | `ScalarAccessBoardDispatchAmoMisaligned.v` | Dispatch misaligned AMO.W/D with the guarded clocked access fault | Q183 | `INTEGRATED` |
| `Q186` | `ScalarAccessBoardExactPmaHalfwordPmpFault.v`, `ScalarAccessBoardExactPmaHighTranslationFault.v` | Match low-half PMP denial and high-half translation fault for split-width exact fetch | Q182, Q184 | `INTEGRATED` |
| `Q187` | `ScalarAccessBoardExactPmaBoundary.v`, `ScalarAccessBoardRelatedReplay.v` | Establish exact reset and sampled boundary relations and generalize schedule replay over the boundary | Q179–Q181 | `INTEGRATED` |
| `Q188` | `ScalarAccessBoardExactPmaHighProtectionFault.v`, `ScalarAccessBoardExactPmaFetchFaultClocked.v` | Match high-half protection denial and compose matched fetch faults into a clocked trap | Q184, Q186, Q187 | `INTEGRATED` |
| `Q189` | `ScalarAccessBoardExactPmaIntWrite.v`, `ScalarAccessBoardExactPmaWfiIdle.v` | Preserve the exact boundary through matched integer writeback and a waiting idle round | Q187 | `INTEGRATED` |
| `Q190` | `ScalarAccessBoardExactPmaFetchTotal.v`, `ScalarAccessBoardExactPmaFetchReplay.v`, `ScalarAccessBoardExactPmaFetchCoherence.v` | Pair both even PC residues through actual fetch and preserve source fetch observations and coherence | Q182, Q184, Q186–Q188 | `INTEGRATED` |
| `Q191` | `ScalarAccessBoardExactPmaFetchFaultReplay.v`, `ScalarAccessBoardExactPmaWfiIdleReplay.v` | Reflect actual fetch-fault rounds and replay finite WFI idle schedules under the exact boundary | Q187–Q190 | `INTEGRATED` |
| `Q192` | `ScalarAccessBoardExactPmaWfiWake.v`, `ScalarAccessBoardExactPmaWfiWakeReplay.v` | Match the real WFI wake retirement and finite idle or wake schedules | Q189, Q191 | `INTEGRATED` |
| `Q193` | `ScalarAccessBoardExactPmaFetchFaultSchedule.v` | Replay finite fetch-fault schedules and lift the source schedule to relaxed execution | Q190–Q191 | `INTEGRATED` |
| `Q194` | `ScalarAccessBoardExactPmaRam.v`, `ScalarAccessBoardExactPmaAlignedLoad.v`, `ScalarAccessBoardExactPmaAlignedLoadReplay.v` | Derive exact RAM permissions and a clocked aligned load with a related endpoint | Q181, Q190 | `INTEGRATED` |
| `Q195` | `ScalarAccessBoardExactPmaBaseAlu.v` | Retire all six encoded base ALU families from the actual sampled fetch | Q189–Q190 | `INTEGRATED` |
| `Q196` | `ScalarAccessBoardExactPmaAlignedStore.v`, `ScalarAccessBoardExactPmaAlignedStoreReplay.v` | Match aligned RAM stores, drain-byte effects, and the full exact endpoint | Q190, Q194 | `INTEGRATED` |
| `Q197` | `ScalarAccessBoardExactPmaActiveReplay.v` | Replay mixed base ALU and fetch-fault schedules from reset into the relaxed board | Q187, Q193, Q195 | `INTEGRATED` |
| `Q198` | `ScalarAccessBoardExactPmaActiveStart.v` | Construct the first admitted base ALU round at reset, including a concrete ADDI image | Q190, Q197 | `INTEGRATED` |
| `Q199` | `ScalarAccessBoardExactPmaWfiEntry.v` | Recover matching WFI entry and the saved successor PC from actual sampled fetch | Q187, Q192 | `INTEGRATED` |
| `Q200` | `ScalarAccessBoardExactPmaAlignedLoadPmpTrap.v` | Match an aligned RAM load PMP trap and factor exact ordinary trap retirement frames | Q188, Q194 | `INTEGRATED` |
| `Q201` | `ScalarAccessBoardExactPmaRvcWrite.v` | Retire certified compressed ALU writeback from an exact matched sampled fetch | Q189–Q190 | `INTEGRATED` |
| `Q202` | `ScalarAccessBoardExactPmaRvcReplay.v` | Derive exact compressed ALU rounds from sampled fetch with certified encodings | Q190, Q195, Q201 | `INTEGRATED` |
| `Q203` | `ScalarAccessBoardExactPmaAlignedStorePmpTrap.v` | Match aligned RAM STORE PMP traps at the exact boundary | Q196, Q200 | `INTEGRATED` |
| `Q204` | `ScalarAccessBoardExactPmaDataTranslationTrap.v` | Match aligned data translation faults at the exact boundary | Q181, Q200 | `INTEGRATED` |
| `Q205` | `ScalarAccessBoardExactPmaMixedReplay.v` | Combine active rounds and WFI entry, idle and wake in a mixed replay | Q192, Q197, Q199 | `INTEGRATED` |
| `Q206` | `ScalarAccessBoardExactPmaActiveInterrupt.v` | Match an active interrupt at the exact PMA board boundary | Q187, Q200 | `INTEGRATED` |
| `Q207` | `ScalarAccessBoardExactPmaAlignedLoadPmpTrap.v` | Extend the clocked aligned LOAD trap to the exact PMA denial route | Q178, Q200 | `INTEGRATED` |
| `Q208` | `ScalarAccessBoardExactPmaDispatchStoreProtection.v` | Dispatch an aligned STORE protection fault from reachable actual sampled fetch | Q203, Q209 | `INTEGRATED` |
| `Q209` | `ScalarAccessBoardExactPmaAlignedStorePmpTrap.v` | Extend the clocked aligned STORE trap to the exact PMA denial route | Q178, Q203 | `INTEGRATED` |
| `Q210` | `ScalarAccessBoardExactPmaDispatchTranslationTrap.v` | Dispatch aligned LOAD and STORE translation traps from reachable actual sampled fetch | Q190, Q204 | `INTEGRATED` |
| `Q211` | `ScalarAccessBoardExactPmaDispatchLoadProtection.v` | Dispatch an aligned LOAD protection fault from reachable actual sampled fetch | Q190, Q207, Q208 | `INTEGRATED` |
| `Q212` | `ScalarAccessBoardExactPmaDispatchRamStore.v` | Dispatch successful aligned RAM STORE after actual sampled fetch | Q196, Q208 | `INTEGRATED` |
| `Q213` | `ScalarAccessBoardExactPmaDispatchRamLoad.v` | Dispatch successful aligned RAM LOAD after actual sampled fetch | Q194, Q208 | `INTEGRATED` |
| `Q214` | `ScalarAccessBoardExactPmaAlignedDataReplay.v` | Classify aligned LOAD and STORE and replay their covered routes | Q208–Q213 | `INTEGRATED` |
| `Q215` | `ScalarAccessBoardExactPmaTimerLoad.v` | Match exact board W8 CLINT time and compare loads | Q177, Q194 | `INTEGRATED` |
| `Q216` | `ScalarAccessBoardExactPmaJump.v` | Carry encoded jump retirement through the exact PMA boundary | Q116, Q162, Q189 | `INTEGRATED` |
| `Q217` | `ScalarAccessBoardExactPmaWfiStart.v` | Construct an actual WFI entry and idle sequence on a reset image | Q198, Q199, Q205 | `INTEGRATED` |
| `Q218` | `ScalarAccessBoardExactPmaBranch.v` | Match exact conditional branch retirement for taken and untaken paths | Q116, Q216 | `INTEGRATED` |
| `Q219` | `ScalarAccessBoardExactPmaTimerStore.v` | Match exact board W8 mtimecmp[0] STORE and CLINT update | Q177, Q209, Q215 | `INTEGRATED` |
| `Q220` | `ScalarAccessBoardExactPmaFence.v` | Carry encoded FENCE and FENCE.I through the exact PMA boundary | Q165, Q189 | `INTEGRATED` |
| `Q221` | `ScalarAccessBoardExactPmaTimerStoreRound.v` | Combine the exact mtimecmp[0] STORE with clocked retirement | Q215, Q219 | `INTEGRATED` |
| `Q222` | `ScalarAccessBoardExactPmaSoftwareTrap.v` | Replay ECALL and breakpoint at the exact boundary | Q162, Q176, Q200 | `INTEGRATED` |
| `Q223` | `ScalarAccessBoardExactPmaRvcControl.v` | Replay compressed branch and jump encodings at the exact boundary | Q171, Q174, Q216, Q218 | `INTEGRATED` |
| `Q224` | `ScalarAccessBoardExactPmaMul.v` | Replay the RV64M integer writeback encodings at the exact boundary | Q159, Q189 | `INTEGRATED` |
| `Q225` | `ScalarAccessBoardExactPmaUpper.v` | Replay raw LUI and AUIPC at the exact boundary | Q159, Q189 | `INTEGRATED` |
| `Q226` | `ScalarAccessBoardExactPmaBaseWriteReplay.v` | Factor exact actual-sampled base integer writeback for raw dispatchers | Q189, Q208 | `INTEGRATED` |
| `Q227` | `ScalarAccessBoardExactPmaZba.v` | Replay all seven raw Zba register encodings under exact PMA | Q175, Q226 | `INTEGRATED` |
| `Q228` | `ScalarAccessBoardExactPmaZbbZbs.v` | Replay certified Zbb and Zbs operations at the exact boundary | Q131, Q226 | `INTEGRATED` |
| `Q229` | `ScalarAccessBoardExactPmaEarlyAddressTrap.v` | Match exact pre-translation address traps and misaligned AMO | Q185, Q200 | `INTEGRATED` |
| `Q230` | `ScalarAccessBoardExactPmaCNop.v` | Replay C.NOP through the exact boundary | Q125, Q189 | `INTEGRATED` |
| `Q231` | `ScalarAccessBoardExactPmaEarlyLrSc.v` | Match pre-translation faults for the four misaligned LR and SC forms | Q155, Q229 | `INTEGRATED` |
| `Q232` | `ScalarAccessBoardExactPmaFpClass.v` | Replay enabled FCLASS.S and FCLASS.D through exact sampled fetch | Q142, Q189 | `INTEGRATED` |
| `Q233` | `ScalarAccessBoardExactPmaIntWrite.v` | Carry the fetched hart relation into exact base writeback dispatch | Q189, Q232 | `INTEGRATED` |
| `Q234` | `ScalarAccessBoardExactPmaXret.v` | Replay privileged returns under the exact runtime PMA table | Q124, Q125, Q166 | `INTEGRATED` |
| `Q235` | `ScalarAccessBoardExactPmaFpMoveToInt.v` | Replay enabled raw FMV.X.W and FMV.X.D through exact sampled fetch | Q145, Q233 | `INTEGRATED` |
| `Q236` | `ScalarAccessBoardExactPmaFpWrite.v` | Carry FP register writeback and accrued flags through the exact board boundary | Q134, Q183, Q189 | `INTEGRATED` |
| `Q237` | `ScalarAccessBoardExactPmaFpRegOps.v` | Replay enabled FP moves into registers and sign injection | Q183, Q236 | `INTEGRATED` |
| `Q238` | `ScalarAccessBoardExactPmaSfence.v` | Replay SFENCE.VMA with the exact direct TLB boundary | Q126, Q166 | `INTEGRATED` |
| `Q239` | `ScalarAccessBoardExactPmaIllegal.v` | Match a certified illegal word from actual sampled fetch | Q188, Q222 | `INTEGRATED` |
| `Q240` | `ScalarAccessBoardExactPmaFpBinary.v` | Replay enabled FP add, subtract, multiply and divide at the exact boundary | Q131, Q135, Q236 | `INTEGRATED` |
| `Q241` | `ScalarAccessBoardExactPmaSfenceSelectedReplay.v` | Reflect actual SFENCE.VMA fetch with certified arbitrary selectors | Q238 | `INTEGRATED` |
| `Q242` | `ScalarAccessBoardExactPmaFpMinMax.v` | Match enabled FMIN/FMAX S/D using framed actual fetch and FP writeback | Q156, Q236 | `INTEGRATED` |
| `Q243` | `ScalarAccessBoardExactPmaLr.v` | Retire successful aligned LR under the exact runtime PMA table | Q153, Q194, Q231 | `INTEGRATED` |
| `Q244` | `ScalarAccessBoardExactPmaSc.v` | Retire aligned SC under the exact table, for match and miss | Q150, Q196, Q231 | `INTEGRATED` |
| `Q245` | `ScalarAccessBoardExactPmaFpSqrt.v` | Replay enabled FSQRT.S/D under the exact boundary | Q139, Q236 | `INTEGRATED` |
| `Q246` | `ScalarAccessBoardExactPmaAmo.v` | Retire aligned AMO with exact PMP/PMA and RAM effects | Q149, Q196, Q229 | `INTEGRATED` |
| `Q247` | `ScalarAccessBoardExactPmaAtomicRam.v` | Derive the mapped RAM region and atomic access checks under the exact PMA table | Q194, Q246 | `INTEGRATED` |
| `Q248` | `ScalarAccessBoardExactPmaFpFma.v` | Replay enabled single and double precision fused multiply-add operations | Q141, Q236 | `INTEGRATED` |
| `Q249` | `ScalarAccessBoardExactPmaFpPrecision.v` | Replay FCVT.S.D and FCVT.D.S with resolved rounding | Q153, Q236 | `INTEGRATED` |
| `Q250` | `ScalarAccessBoardExactPmaFpCompare.v` | Replay FP comparisons with accrued flags and shared integer writeback | Q140, Q233 | `INTEGRATED` |
| `Q251` | `ScalarAccessBoardExactPmaFpToInt.v` | Replay FCVT.W.S with the actual symbolic decoder | Q152, Q250 | `INTEGRATED` |
| `Q252` | `ScalarAccessBoardExactPmaAtomicRound.v` | Share exact clocked retirement after atomic address translation | Q143, Q243–Q246 | `INTEGRATED` |
| `Q253` | `ScalarAccessBoardExactPmaFpFromInt.v` | Replay certified integer to floating-point conversions | Q236, Q249 | `INTEGRATED` |
| `Q254` | `ScalarAccessBoardExactPmaFpToIntCertified.v` | Replay certified RV64 FP to integer formats with accrued flags | Q250, Q251 | `INTEGRATED` |
| `Q255` | `ScalarAccessBoardExactPmaFpFromIntSymbolic.v` | Discharge the FCVT.S.W decoder certificate symbolically | Q253 | `INTEGRATED` |
| `Q256` | `ScalarAccessBoardExactPmaScPhysical.v` | Share verified exact SC physical announcement, permission and commit | Q244, Q247 | `INTEGRATED` |
| `Q257` | `ScalarAccessBoardExactPmaLrTrap.v` | Replay aligned LR.W/D noncanonical Sv39 load page faults | Q204, Q243 | `INTEGRATED` |
| `Q258` | `ScalarAccessBoardExactPmaAmoTrap.v` | Replay aligned AMO.W/D noncanonical Sv39 store page faults | Q229, Q246 | `INTEGRATED` |
| `Q259` | `ScalarAccessBoardExactPmaMscratchRead.v` | Replay M-mode CSRRS mscratch reads from actual fetch | Q233, Q236 | `INTEGRATED` |
| `Q260` | `ScalarAccessBoardExactPmaScTrap.v` | Replay aligned SC.W/D noncanonical Sv39 store page faults | Q244, Q258 | `INTEGRATED` |
| `Q261` | `ScalarAccessAtomicCachedTranslationFault.v` | Pair cached Sv39 translation faults for aligned atomics | Q181, Q257–Q260 | `INTEGRATED` |
| `Q262` | `ScalarAccessBoardExactPmaLrCachedFault.v` | Replay aligned LR.W/D cached Sv39 load page faults | Q257, Q261 | `INTEGRATED` |
| `Q263` | `ScalarAccessBoardExactPmaScCachedTrap.v` | Replay aligned SC.W/D cached Sv39 store page faults | Q260, Q261 | `INTEGRATED` |
| `Q264` | `ScalarAccessBoardExactPmaAmoCachedTrap.v` | Replay aligned AMO.W/D cached Sv39 store page faults | Q258, Q261 | `INTEGRATED` |
| `Q265` | `ScalarAccessBoardExactPmaWalkAddressTrap.v` | Compose exact address traps with nonempty PTE-read traces | Q229, Q261 | `INTEGRATED` |
| `Q266` | `ScalarAccessAtomicStructuralWalkFault.v` | Pair structural Sv39 page-walk faults for atomic accesses | Q261, Q265 | `INTEGRATED` |
| `Q267` | `ScalarAccessBoardExactPmaFpFromIntDoubleWord.v` | Discharge the FCVT.D.W decoder certificate symbolically | Q253, Q255 | `INTEGRATED` |
| `Q268` | `ScalarAccessBoardExactPmaLrWalkedFault.v` | Replay aligned LR.W/D structural Sv39 walk faults from actual fetch | Q265, Q266 | `INTEGRATED` |
| `Q269` | `ScalarAccessBoardExactPmaScWalkTrap.v` | Replay aligned SC.W/D structural Sv39 walk faults from actual fetch | Q265, Q266 | `INTEGRATED` |
| `Q270` | `ScalarAccessBoardExactPmaFpFromIntSingleUnsignedWord.v` | Discharge the FCVT.S.WU decoder certificate symbolically | Q253, Q255 | `INTEGRATED` |
| `Q271` | `ScalarAccessBoardExactPmaAmoWalkedFault.v` | Replay aligned AMO.W/D structural Sv39 walk faults from actual fetch | Q265, Q266, Q268 | `INTEGRATED` |
| `Q272` | `ScalarAccessBoardExactPmaFpFromIntDoubleUnsignedWord.v` | Discharge the FCVT.D.WU decoder certificate symbolically | Q267, Q270 | `INTEGRATED` |
| `Q273` | `ScalarAccessBoardExactPmaFpFromIntLong.v` | Derive raw single-precision conversions of 64-bit integers | Q253, Q270 | `INTEGRATED` |
| `Q274` | `ScalarAccessBoardExactPmaMscratchRead.v` | Extend zero-source mscratch reads to CSRRC and immediate forms | Q259 | `INTEGRATED` |
| `Q275` | `ScalarAccessAtomicLeafWalkFault.v` | Pair atomic regular-permission denial at a walked terminal PTE | Q261, Q266 | `INTEGRATED` |
| `Q276` | `ScalarAccessBoardExactPmaFpFromIntDoubleLong.v` | Derive raw double-precision conversions of 64-bit integers | Q267, Q273 | `INTEGRATED` |
| `Q277` | `ScalarAccessBoardExactPmaFpToIntWord.v` | Derive raw single-precision FP to RV64 word conversion decode | Q251, Q254 | `INTEGRATED` |
| `Q277b` | `ScalarAccessBoardExactPmaFpToIntDoubleWord.v` | Derive raw double-precision FP to RV64 word conversion decode | Q251, Q254, Q277 | `INTEGRATED` |
| `Q278` | `ScalarAccessAtomicAdWalkFault.v` | Pair walked atomic leaf faults for missing A/D bits | Q261, Q275 | `INTEGRATED` |
| `Q279` | `ScalarAccessAtomicFaultWalkPartition.v` | Derive structural or denied-leaf evidence from the source walk | Q266, Q275 | `INTEGRATED` |
| `Q280` | `ScalarAccessBoardExactPmaAtomicWalkTranslationFault.v` | Derive the paired Sail atomic translation from the source walk fault | Q266, Q275, Q278, Q279 | `INTEGRATED` |
| `Q281` | `ScalarAccessBoardExactPmaLrWalkTranslationFault.v` | Replay LR.W/D source walk faults from actual fetch without a paired-walk premise | Q265, Q268, Q280 | `INTEGRATED` |
| `Q282` | `ScalarAccessBoardExactPmaAmoWalkTranslationFault.v` | Replay AMO.W/D source walk faults from actual fetch without a paired-walk premise | Q265, Q271, Q280 | `INTEGRATED` |
| `Q283` | `ScalarAccessBoardExactPmaScWalkTranslationFault.v` | Replay SC.W/D source walk faults from actual fetch without a paired-walk premise | Q265, Q269, Q280 | `INTEGRATED` |
| `Q284` | `ScalarAccessBoardExactPmaFpToIntLong.v` | Derive raw single-precision FP to RV64 long conversion decode | Q254, Q277 | `INTEGRATED` |
| `Q285` | `ScalarAccessBoardExactPmaLrPmpFault.v` | Pair the actual LoadReserved physical load access fault on PMP denial | Q243, Q247 | `INTEGRATED` |
| `Q286` | `ScalarAccessBoardExactPmaScPmpFault.v` | Pair the actual StoreConditional physical access fault on PMP denial | Q244, Q256 | `INTEGRATED` |
| `Q287` | `ScalarAccessBoardExactPmaFpToIntDoubleLong.v` | Derive raw double-precision FP to RV64 long conversion decode | Q277b, Q284 | `INTEGRATED` |
| `Q288` | `ScalarAccessBoardExactPmaLrVirtualPmpFault.v` | Lift actual LR PMP denial through virtual read and recover its original VA | Q243, Q285 | `INTEGRATED` |
| `Q289` | `ScalarAccessBoardExactPmaLrPmpTrap.v` | Replay actual sampled LR.W/D with denied physical PMP after translation | Q243, Q265, Q288 | `INTEGRATED` |
| `Q290` | `ScalarAccessBoardExactPmaScVirtualPmpFault.v` | Compose denied physical SC through actual generated execution | Q286 | `INTEGRATED` |
| `Q291` | `ScalarAccessBoardExactPmaScPmpTrap.v` | Replay actual sampled SC.W/D with denied physical PMP after translation | Q265, Q286, Q290 | `INTEGRATED` |
| `Q292` | `ScalarAccessBoardExactPmaAmoPmpFault.v` | Check actual AMO address announcement denial before the RAM operation | Q247 | `INTEGRATED` |
| `Q293` | `ScalarAccessBoardExactPmaScPmaFault.v` | Pair source and generated SC PMA denials across the physical space | Q169, Q286 | `INTEGRATED` |
| `Q294` | `ScalarAccessBoardExactPmaAmoExecutePmpFault.v` | Compose generated AMO after successful translation and failed PMP | Q292 | `INTEGRATED` |
| `Q295` | `ScalarAccessBoardExactPmaAmoPmpTrap.v` | Replay actual sampled AMO PMP faults after successful translation | Q289, Q291, Q294 | `INTEGRATED` |
| `Q296` | `ScalarAccessBoardExactPmaAtomicPolicy.v` | Classify exact source atomic PMA eligibility by RAM interval | Q169, Q247 | `INTEGRATED` |
| `Q297` | `ScalarAccessBoardExactPmaScVirtualPmaFault.v` | Compose generated SC instruction-body PMA denial after data translation | Q290, Q293 | `INTEGRATED` |
| `Q298` | `ScalarAccessBoardExactPmaLrPmaFault.v` | Pair source and generated LR PMA denials across the physical space | Q293, Q296 | `INTEGRATED` |
| `Q299` | `ScalarAccessBoardExactPmaScPmaTrap.v` | Replay sampled SC PMA denial after successful data translation | Q293, Q297 | `INTEGRATED` |
| `Q300` | `ScalarAccessBoardExactPmaAmoPmaFault.v` | Pair source and generated Atomic PMA denial across physical addresses | Q293, Q296 | `INTEGRATED` |
| `Q301` | `ScalarAccessBoardExactPmaLrVirtualPmaFault.v` | Compose generated LR virtual PMA denial after translation | Q288, Q298 | `INTEGRATED` |
| `Q302` | `ScalarAccessBoardExactPmaLrPmaTrap.v` | Replay sampled LR PMA denial after successful data translation | Q289, Q301 | `INTEGRATED` |
| `Q303` | `ScalarAccessBoardExactPmaAmoExecutePmaFault.v` | Compose generated AMO after successful translation and denied PMA | Q294, Q300 | `INTEGRATED` |
| `Q304` | `ScalarAccessBoardExactPmaAmoPmaTrap.v` | Replay sampled AMO PMA denial after successful data translation | Q295, Q303 | `INTEGRATED` |
| `Q305` | `ScalarAccessBoardExactPmaLrProtectionFault.v` | Pair LR protection rejection when PMP or PMA denies | Q285, Q296, Q298 | `INTEGRATED` |
| `Q306` | `ScalarAccessBoardExactPmaAmoProtectionFault.v` | Pair AMO protection rejection when PMP or PMA denies | Q292, Q296, Q300 | `INTEGRATED` |
| `Q307` | `ScalarAccessBoardExactPmaScProtectionFault.v` | Pair both SC protection paths when PMP or PMA denies | Q286, Q293, Q296 | `INTEGRATED` |
| `Q308` | `ScalarAccessBoardExactPmaAmoProtectionTrap.v` | Replay sampled AMO with unified PMP or PMA rejection | Q304, Q306 | `INTEGRATED` |
| `Q309` | `ScalarAccessBoardExactPmaLrProtectionTrap.v` | Replay sampled LR with unified PMP or PMA rejection | Q302, Q305 | `INTEGRATED` |
| `Q310` | `ScalarAccessBoardExactPmaScProtectionTrap.v` | Replay sampled SC with unified PMP or PMA rejection | Q299, Q307 | `INTEGRATED` |
| `Q311` | `ScalarAccessBoardExactPmaAtomicTranslationFault.v` | Pair every source atomic translation fault with actual generated translation | Q257, Q261, Q280 | `INTEGRATED` |
| `Q312` | `ScalarAccessBoardExactPmaAtomicBusFault.v` | Exclude late atomic RAM bus faults after exact PMA acceptance | Q296 | `INTEGRATED` |
| `Q313` | `ScalarAccessBoardExactPmaAtomicSourceCases.v` | Classify aligned atomic source data outcomes from the actual board | Q296, Q312 | `INTEGRATED` |
| `Q314` | `ScalarAccessBoardExactPmaScTranslationFault.v` | Replay every source SC translation fault from actual sampled fetch | Q269, Q311 | `INTEGRATED` |
| `Q315` | `ScalarAccessBoardExactPmaLrAlignedRound.v` | Derive the whole aligned LR round from sampled fetch and source classification | Q311, Q313 | `INTEGRATED` |
| `Q316` | `ScalarAccessBoardExactPmaScComplete.v` | Derive the whole aligned SC round from sampled fetch and source classification | Q310, Q313, Q314 | `INTEGRATED` |
| `Q317` | `ScalarAccessBoardExactPmaAmoTranslationFault.v` | Replay every source AMO translation fault from actual sampled fetch | Q282, Q311 | `INTEGRATED` |
| `Q318` | `ScalarAccessBoardExactPmaAmoAlignedRound.v` | Derive the whole aligned AMO round from sampled fetch and source classification | Q308, Q313, Q317 | `INTEGRATED` |
| `Q319` | `ScalarAccessAtomicDecodeOpcode.v` | Recover the raw atomic opcode from source decoder output | Q229 | `INTEGRATED` |
| `Q320` | `ScalarAccessBoardExactPmaLrDecodedRound.v` | Select aligned or misaligned LR from decoded sampled fetch | Q315, Q319 | `INTEGRATED` |
| `Q321` | `ScalarAccessBoardExactPmaScDecodedRound.v` | Select aligned or misaligned SC from decoded sampled fetch | Q316, Q319 | `INTEGRATED` |
| `Q322` | `ScalarAccessBoardExactPmaAmoEncodedRound.v` | Select aligned or misaligned AMO from encoded sampled fetch | Q229, Q318 | `INTEGRATED` |
| `Q323` | `ScalarAccessBoardMachinePmmLegalize.v` | Preserve machine PMM in the generated CSR legalizer | Q298, Q320 | `INTEGRATED` |
| `Q324` | `ScalarAccessAmoDecodeComplete.v` | Reconstruct the raw AMO encoding from the decoded source instruction | Q319 | `INTEGRATED` |
| `Q325` | `ScalarAccessBoardExactPmaAmoDecodedRound.v` | Replay arbitrary source-decoded AMO via exact sampled dispatch | Q322, Q324 | `INTEGRATED` |
| `Q326` | `ScalarAccessBoardExactPmaZbsRegister.v` | Derive the generated decoder and exact replay for the raw register BEXT encoding | Q277 | `INTEGRATED` |
| `Q326a` | `ScalarAccessZbsBextDecode.v` | Check pure source and generated BEXT decoding for all register fields | Q326 | `INTEGRATED` |
| `Q327` | `ScalarAccessBoardExactPmaMscratchWrite.v` | Replay machine CSRRW mscratch from actual exact-PMA sampled fetch | Q274, Q325 | `INTEGRATED` |
| `Q328` | `ScalarAccessBoardMachinePmmCsrWrite.v` | Preserve PMM through the generated mseccfg read, legalize, write, and read-back | Q323 | `INTEGRATED` |
| `Q329` | `ScalarAccessBoardMachinePmmCsrReject.v` | Show the configured generated Machine-mode mseccfg CSR instruction body is illegal and leaves registers unchanged | Q323 | `INTEGRATED` |
| `Q330` | `ScalarAccessBoardExactPmaDecodedDataEncoding.v` | Derive the existing scalar fetch-encoding classifier from the source decoder | Q320, Q325 | `INTEGRATED` |
| `Q331` | `ScalarAccessBoardMachinePmmCsrExecute.v` | Lift the configured mseccfg rejection to generated CSRReg and CSRImm execution | Q329 | `INTEGRATED` |
| `Q332` | `ScalarAccessBoardMachinePmmSourceCsrReject.v` | Prove RocqVM mseccfg reads and writes fail in every privilege mode | Q329, Q331 | `INTEGRATED` |
| `Q333` | `ScalarAccessBoardMachinePmmCsrDecode.v` | Check source and generated mseccfg CSRRW decode for every register pair | Q331, Q332 | `INTEGRATED` |
| `Q334` | `ScalarAccessBoardExactPmaIllegal.v` | Factor exact illegal-instruction retirement and trap from sampled fetch and active dispatch | Q329, Q331 | `INTEGRATED` |
| `Q335` | `ScalarAccessBoardExactPmaMseccfgTrap.v` | Replay machine CSRRW mseccfg as an exact illegal-instruction trap from sampled fetch | Q331, Q332, Q333, Q334 | `INTEGRATED` |
| `Q336` | `ScalarAccessCsrDecodeComplete.v` | Recover all register and immediate CSR encodings from source decoder output | Q319 | `INTEGRATED` |
| `Q337` | `ScalarAccessBoardExactPmaDecodedDataRound.v` | Replay decoded integer load and store with the existing aligned physical route | Q330 | `INTEGRATED` |
| `Q338` | `ScalarAccessBoardExactPmaMachineCsrWriteRound.v` | Select mscratch retirement or mseccfg trap from decoded CSRRW sampled fetch | Q327, Q335, Q336 | `INTEGRATED` |
| `Q339` | `ScalarAccessBoardExactPmaMisalignedRamPolicy.v` | Extract generated priority PMA and split policy for odd in-RAM halfwords | Q327, Q330 | `INTEGRATED` |
| `Q340` | `ScalarAccessBoardMachinePmmFramedChain.v` | Preserve machine PMM from reset across chains with explicit control frames | Q323, Q328 | `INTEGRATED` |
| `Q341` | `ScalarAccessBoardExactPmaMisalignedRamLoad.v` | Match a successful misaligned integer RAM load through one virtual fragment | Q77, Q330 | `INTEGRATED` |
| `Q342` | `ScalarAccessBoardMachinePmmFramedReplay.v` | Obtain actual framed Sail schedules with machine PMM disabled at each input | Q340 | `INTEGRATED` |
| `Q343` | `ScalarAccessAlignedLoadMacro.v` | Share load retirement between aligned and misaligned exact RAM read traces | Q341 | `INTEGRATED` |
| `Q344` | `ScalarAccessReadRangeSuccessTrace.v` | Derive successful ordinary bus traces from successful direct read ranges | Q341 | `INTEGRATED` |
| `Q345` | `ScalarAccessBoardExactPmaMisalignedRamLoadMacro.v` | Compose a misaligned single-fragment RAM read with generated load retirement | Q341, Q343 | `INTEGRATED` |
| `Q346` | `ScalarAccessBoardExactPmaMisalignedRamLoadReplay.v` | Preserve the exact replay invariant after a matched misaligned RAM load | Q344, Q345 | `INTEGRATED` |
| `Q347` | `ScalarAccessBoardExactPmaMisalignedRamLoadRound.v` | Replay a decoded sampled misaligned RAM load with Bare data translation | Q330, Q346 | `INTEGRATED` |
| `Q348` | `ScalarAccessBoardExactPmaRamRange.v` | Establish exact in-RAM PMA permissions for arbitrary byte lengths from one to eight | Q339, Q341 | `INTEGRATED` |
| `Q349` | `ScalarAccessBoardExactPmaTwoFragmentRamLoad.v` | Match two exact-PMA RAM load fragments in source walk and read order | Q344, Q348 | `INTEGRATED` |
| `Q350` | `ScalarAccessBoardExactPmaMisalignedRamStore.v` | Match a successful misaligned RAM store and its byte drain through one virtual fragment | Q77, Q341 | `INTEGRATED` |
| `Q351` | `ScalarAccessMachinePmpRamChunks.v` | Derive successful source RAM chunk checks for Machine mode with an all-off PMP table | Q341, Q349 | `INTEGRATED` |
| `Q352` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro.v` | Retire a complete generated and source LOAD from paired cross-page fragments | Q349 | `INTEGRATED` |
| `Q353` | `ScalarAccessDecodedDataOpcode.v` | Isolate pure source load and store opcode inversion from board imports | Q330 | `INTEGRATED` |
| `Q354` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadReplay.v` | Replay a matched cross-page load and preserve the exact board boundary | Q349, Q352 | `INTEGRATED` |
| `Q355` | `ScalarAccessZbsBextSourceDecode.v` | Derive the raw BEXT selectors and generated decode from source decode | Q326a | `INTEGRATED` |
| `Q356` | `ScalarAccessBoardExactPmaMisalignedRamStoreMacro.v` | Retire a single-fragment misaligned RAM STORE from matched states | Q350 | `INTEGRATED` |
| `Q357` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadRound.v` | Dispatch decoded sampled cross-page LOAD through paired RAM translations | Q347, Q354 | `INTEGRATED` |
| `Q358` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadRound.v` | Replay decoded singleton misaligned LOAD across Bare and paged effective modes | Q346, Q347 | `INTEGRATED` |
| `Q359` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadFault.v` | Pair low RAM read with a high virtual translation fault and retained middle TLB | Q349 | `INTEGRATED` |
| `Q360` | `ScalarAccessReadRangePolicyTrace.v` | Recover allowed PMP checks and read-only requests from source chunk traces | Q344 | `INTEGRATED` |
| `Q362` | `ScalarAccessBoardTrapExcinstOffset.v` | Frame the configured non-H trap handler over instruction-offset differences | Q359 | `INTEGRATED` |
| `Q363` | `ScalarAccessServedSingleReadRange.v` | Recover the precise served walk and PMP result from a successful singleton source read | Q360 | `INTEGRATED` |
| `Q364` | `ScalarAccessServedReadChunkRange.v` | Recover physical RAM containment from successful scalar chunks and their served bus trace | Q363 | `INTEGRATED` |
| `Q365` | `ScalarAccessBoardExactPmaLoadTranslationContext.v` | Match the high failing source walk with the generated load exception context | Q359 | `INTEGRATED` |
| `Q366` | `ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize.v` | Preserve exact trap observations and boundary through the offset-aware handler | Q362 | `INTEGRATED` |
| `Q367` | `ScalarAccessBoardExactPmaServedSingleLoad.v` | Derive exact singleton LOAD route from served source success | Q363, Q364 | `INTEGRATED` |
| `Q368` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultReplay.v` | Match high-page LOAD fault from actual fetch and preserve the middle TLB | Q359, Q365, Q366 | `INTEGRATED` |
| `Q369` | `ScalarAccessBoardExactPmaServedSingleLoadRound.v` | Use a served source LOAD outcome in singleton sampled replay | Q358, Q367 | `INTEGRATED` |
| `Q370` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultRound.v` | Replay source-decoded sampled LOAD with a served high translation fault | Q368 | `INTEGRATED` |
| `Q371` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault.v` | Pair cross-page load short-circuit on low translation failure | Q365 | `INTEGRATED` |
| `Q372` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound.v` | Replay a sampled cross-page LOAD through a served low translation fault | Q366, Q371 | `INTEGRATED` |
| `Q373` | `ScalarAccessReadRangePageFaultTrace.v` | Recover the source walk or the low read followed by a high failing walk | Q360 | `INTEGRATED` |
| `Q374` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound.v` | Replay a sampled singleton misaligned LOAD through a served paged translation fault | Q365, Q366 | `INTEGRATED` |
| `Q375` | `ScalarAccessBoardExactPmaServedTwoFragmentPageFault.v` | Recover either exact cross-page translation-fault route from an actual served source page fault | Q373, Q364 | `INTEGRATED` |
| `Q376` | `ScalarAccessServedTwoReadRanges.v` | Split a successful source read and RAM trace into two served singleton reads | Q363 | `INTEGRATED` |
| `Q377` | `ScalarAccessBoardExactPmaLoadFragmentDenial.v` | Match an arbitrary-width exact PMA rejection and a low-fragment split LOAD fault | Q348, Q365 | `INTEGRATED` |
| `Q379` | `ScalarAccessBoardExactPmaServedTwoFragmentPageFaultRound.v` | Replay a served cross-page source page fault through its identified fragment | Q370, Q372, Q375 | `INTEGRATED` |
| `Q380` | `ScalarAccessBoardExactPmaServedTwoFragmentLoad.v` | Recover both exact RAM fragment routes from a successful served cross-page LOAD | Q364, Q376 | `INTEGRATED` |
| `Q381` | `ScalarAccessBoardExactPmaServedTwoFragmentLoadRound.v` | Replay a sampled cross-page LOAD from the equivalent served-source guard | Q357, Q380 | `INTEGRATED` |
| `Q382` | `ScalarAccessBoardExactPmaLoadFragmentPmpDenial.v` | Match a denied RAM chunk and the preceding successful read prefix within a fragment | Q348 | `INTEGRATED` |
| `Q383` | `ScalarAccessBoardExactPmaServedSplitPageFaultRound.v` | Replay a served cross-page page fault from a reference fetch without a fragment selector | Q371, Q372, Q375 | `INTEGRATED` |
| `Q384` | `ScalarAccessBoardExactPmaServedSingleFragmentLoadPageFaultRound.v` | Replay a paged singleton misaligned LOAD from a served source page fault | Q373, Q374 | `INTEGRATED` |
| `Q385` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound.v` | Replay the sampled low-page PMA LOAD fault and preserve the TLB after the low translation | Q366, Q377 | `INTEGRATED` |
| `Q386` | `ScalarAccessReadRangeFaultSuccessTrace.v`, `ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault.v` | Match the served successful prefix and the exact low-fragment PMP fault in the generated split LOAD | Q382 | `INTEGRATED` |
| `Q387` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadPmaDenial.v` | Match the paged singleton PMA fault in the generated misaligned LOAD | Q377 | `INTEGRATED` |
| `Q388` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFault.v` | Match a high PMA failure after the low RAM fragment and high successful walk | Q349, Q377 | `INTEGRATED` |
| `Q389` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadPmaFaultRound.v` | Replay a sampled singleton PMA fault using the same matched trap proof as the split low fault | Q385, Q387 | `INTEGRATED` |
| `Q390` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound.v` | Replay a sampled low-fragment PMP fault including the successful read prefix and denied chunk VA | Q386 | `INTEGRATED` |
| `Q391` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFaultRound.v` | Replay a sampled high PMA fault after a low RAM fragment | Q388 | `INTEGRATED` |
| `Q392` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFault.v` | Match the high PMP failure after low RAM, high translation, and high successful read prefix | Q386, Q388 | `INTEGRATED` |
| `Q393` | `ScalarAccessServedReadRangeAccessFault.v` | Classify a served source range access fault and distinguish denied PMP from an out-of-range RAM response | Q376 | `INTEGRATED` |
| `Q394` | `ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFaultRound.v` | Replay the sampled high PMP fault at the denied chunk's VA with the post-high TLB | Q392 | `INTEGRATED` |
| `Q395` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadPmpDenial.v` | Match a paged singleton PMP fault in the generated misaligned LOAD | Q386 | `INTEGRATED` |
| `Q396` | `ScalarAccessBoardExactPmaServedTwoFragmentAccessFault.v` | Classify an actual served cross-page access fault at either fragment | Q380, Q393 | `INTEGRATED` |
| `Q397` | `ScalarAccessBoardExactPmaSingleFragmentRamLoadPmpDenialRound.v` | Replay a sampled singleton PMP fault using the same matched trap proof as the split low fault | Q390, Q395 | `INTEGRATED` |
| `Q398` | `ScalarAccessBoardMainMemoryReadFault.v` | Derive exact RAM containment and PMP rejection from a served main-memory chunk fault | Q393 | `INTEGRATED` |
| `Q399` | `ScalarAccessBoardExactPmaServedSplitAccessFaultRound.v` | Replay a served cross-page source access fault through the identified translation, PMA or RAM PMP route | Q396, Q398 | `INTEGRATED` |
| `Q400` | `ScalarAccessBoardExactPmaServedSingleFragmentLoadAccessFaultRound.v` | Replay a served paged singleton source access fault and retain its observed VA and TLB | Q393, Q397, Q398 | `INTEGRATED` |
| `Q402` | `ScalarAccessBoardExactPmaBareLoadDenial.v` | Match singleton Bare LOAD PMA/PMP data faults and show the denied address is the trap value | Q377, Q382 | `INTEGRATED` |
| `Q403` | `ScalarAccessWriteRangePageFaultTrace.v` | Distinguish split-store page faults and preserve the source result buffer, trace order and TLB | Q350 | `INTEGRATED` |
| `Q404` | `ScalarAccessBoardExactPmaBareLoadDenialRound.v` | Replay a sampled misaligned Bare LOAD through exact PMA or RAM PMP denial | Q402 | `INTEGRATED` |
| `Q405` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreFault.v` | Match the actual split STORE high translation fault after the committed low RAM write | Q350, Q403 | `INTEGRATED` |
| `Q406` | `ScalarAccessBoardExactPmaBareMisalignedRamStoreReplay.v`, `ScalarAccessBoardExactPmaBareMisalignedRamStoreRound.v` | Replay source-decoded sampled Bare misaligned RAM STORE with cache coherence for disjoint writes | Q356 | `INTEGRATED` |
| `Q407` | `ScalarAccessBoardExactPmaSingleFragmentRamStoreReplay.v`, `ScalarAccessBoardExactPmaSingleFragmentRamStoreRound.v` | Replay a misaligned RAM STORE after a served singleton translation in Bare or paged mode | Q356, Q406 | `INTEGRATED` |
| `Q408` | `ScalarAccessBoardExactPmaServedBareLoadAccessFaultRound.v` | Replay a misaligned Bare LOAD access fault directly from its served source result | Q393, Q398, Q404 | `INTEGRATED` |
| `Q409` | `ScalarAccessServedSingleStoreRange.v` | Recover the precise RAM route and intended bytes from a nonempty served source STORE buffer | Q350 | `INTEGRATED` |
| `Q410` | `ScalarAccessBoardExactPmaServedSingleFragmentRamStoreRound.v` | Replay a successful singleton RAM STORE from an equivalent served source guard | Q407, Q409 | `INTEGRATED` |
| `Q411` | `ScalarAccessBoardExactPmaTwoFragmentRamStore.v` | Match ordered successful cross-page STORE data runs through the explicit intermediate RAM | Q350 | `INTEGRATED` |
| `Q412` | `ScalarAccessWriteRangeServedPageFault.v` | Recover served split STORE walks and the canonical low drain on the actual intermediate RAM | Q403, Q350 | `INTEGRATED` |
| `Q413` | `ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam.v` | Finalize a matched generated trap after the active instruction has updated RAM | Q366 | `INTEGRATED` |
| `Q414` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreReplay.v`, `ScalarAccessBoardExactPmaTwoFragmentRamStoreRound.v` | Replay a sampled successful split RAM STORE with both committed cache ranges | Q411, Q407 | `INTEGRATED` |
| `Q415` | `ScalarAccessVirtualSplitStoreLowFault.v` | Stop the actual split STORE at a low translation fault and preserve input RAM | Q79 | `INTEGRATED` |
| `Q416` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay.v`, `ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultRound.v` | Replay a sampled split STORE high translation fault after the committed low write | Q405, Q413 | `INTEGRATED` |
| `Q417` | `ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay.v` | Match a paged misaligned STORE translation fault before any write | Q366, Q415 | `INTEGRATED` |
| `Q418` | `ScalarAccessBoardExactPmaServedSplitStoreHighPageFaultRound.v` | Replay a high STORE page fault from a served source result and low-commit cache guard | Q412, Q416, Q421 | `INTEGRATED` |
| `Q419` | `ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultRound.v` | Replay the sampled low or singleton paged STORE translation fault | Q417 | `INTEGRATED` |
| `Q420` | `ScalarAccessBoardExactPmaServedStoreEarlyPageFaultRound.v` | Replay a low or singleton STORE page fault directly from the served source result | Q403, Q419 | `INTEGRATED` |
| `Q421` | `ScalarAccessServedStoreFragmentPma.v` | Prove that a successful positive-width STORE fragment served by RAM selects MainMemory | Q350 | `INTEGRATED` |
| `Q422` | `ScalarAccessWriteRangeSuccessTrace.v` | Decompose a successful source split STORE into the first walk, write, drain and remaining access | Q350 | `INTEGRATED` |
| `Q423` | `ScalarAccessServedSplitStoreRange.v` | Recover both exact RAM routes from a successful served split STORE and a nonempty final buffer | Q409, Q412, Q421, Q422 | `INTEGRATED` |
| `Q424` | `ScalarAccessBoardExactPmaServedSplitRamStoreRound.v` | Replay sampled successful split STORE from actual served source data and physical write ranges | Q414, Q423 | `INTEGRATED` |
| `Q425` | `ScalarAccessBoardExactPmaStoreFragmentDenial.v` | Match exact PMA denial before a singleton or split-low STORE writes bytes | Q415 | `INTEGRATED` |
| `Q426` | `ScalarAccessBoardExactPmaStoreFragmentPmpDenial.v` | Match an arbitrary supported RAM STORE fragment PMP denial in Bare and paged modes | Q387 | `INTEGRATED` |
| `Q427` | `ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultReplay.v`, `ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultRound.v` | Replay the sampled STORE PMA denial at the first fragment and keep the data TLB | Q425 | `INTEGRATED` |
| `Q428` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFault.v` | Match a high PMA failure after the low RAM commit and successful high translation | Q405, Q425 | `INTEGRATED` |
| `Q429` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultReplay.v`, `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultRound.v` | Replay the sampled high STORE PMA failure with the committed low bytes and final TLB | Q413, Q428 | `INTEGRATED` |
| `Q430` | `ScalarAccessBoardExactPmaMisalignedRamStorePmpDenial.v` | Match singleton or split-low STORE PMP denial before any RAM write | Q426 | `INTEGRATED` |
| `Q431` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFault.v` | Match high STORE PMP denial after the low commit and successful high translation | Q426, Q428 | `INTEGRATED` |
| `Q432` | `ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay.v`, `ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultRound.v` | Replay a sampled initial STORE PMP denial at the denied chunk virtual address | Q427, Q430 | `INTEGRATED` |
| `Q433` | `ScalarAccessWriteRangeAccessFaultTrace.v`, `ScalarAccessWriteRangeServedAccessFault.v` | Distinguish STORE access-fault reasons and preserve source partial-commit trace and buffer | Q403, Q422 | `INTEGRATED` |
| `Q434` | `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay.v`, `ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultRound.v` | Replay a sampled high STORE PMP failure with low commit and high TLB | Q429, Q431 | `INTEGRATED` |
| `Q435` | `ScalarAccessBoardExactPmaServedStoreInitialAccessFaultRound.v` | Replay an initial STORE access fault using the exact served source descriptor, VA, and TLB | Q417, Q433 | `INTEGRATED` |
| `Q436` | `ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound.v` | Replay a served high STORE access fault after the low RAM commit | Q433, Q434, Q435 | `INTEGRATED` |
| `Q438` | `ScalarAccessWriteRangeServedIoFault.v` | Characterize the first failed I/O write under the source RAM-only route | Q433 | `INTEGRATED` |
| `Q896` | `ScalarAccessBoardExactPmaRawCompressedStorePageFaultFromActualSchedule.v` | Select singleton or split route for actual compressed STORE page faults | Q893, Q894 | `INTEGRATED (unified matcher; reset dispatcher checked)` |
| `Q897` | `ScalarAccessBoardExactPmaCompressedTimerStoreRound.v`, `ScalarAccessBoardExactPmaObservedCompressedTimerStore.v` | Reflect C.SD and C.SDSP CLINT timer writes and their exact device transactions | Q895 | `INTEGRATED (clocked round, actual retirement and device adapter checked, reset dispatcher checked)` |
| `Q898` | `ScalarAccessTvecWrite.v`, `ScalarAccessBoardTvecWrite.v`, `ScalarAccessBoardExactPmaObservedTvecWrite.v` | Match exact machine CSRRW and CSRRWI on mtvec and stvec | Q895 | `INTEGRATED (actual matcher; reset dispatcher checked)` |
| `Q899` | `ScalarAccessTvecModify.v`, `ScalarAccessTvecModifyBody.v`, `ScalarAccessBoardTvecModify.v`, `ScalarAccessBoardExactPmaObservedTvecModify.v` | Match exact machine CSRRS/CSRRC and immediate counterparts on mtvec and stvec | Q898 | `INTEGRATED (actual matcher; reset dispatcher checked)` |
| `Q900` | `ScalarAccessMhartidRead.v`, `ScalarAccessBoardExactPmaObservedMhartidRead.v` | Replay mhartid reads by the four zero-source CSR encodings with arbitrary destination | Q898 | `INTEGRATED (actual matcher; reset dispatcher checked)` |
| `Q901` | `ScalarAccessBoardExactPmaMisalignedBareStoreFaultFromActual.v`, `ScalarAccessBoardExactPmaCompressedMisalignedBareStoreTrap.v`, `ScalarAccessBoardExactPmaRawCompressedBareStoreFaultSchedule.v` | Derive the exact source access fault and clocked replay for compressed Bare STORE | Q896 | `INTEGRATED (computed Bare matcher checked, reset dispatcher checked)` |
| `Q902` | `ScalarAccessBoardExactPmaCompressedTimerWordStoreRound.v`, `ScalarAccessBoardExactPmaObservedCompressedTimerWordStore.v` | Replay C.SW and C.SWSP writes to either half of mtime and mtimecmp[0] | Q897 | `INTEGRATED (clocked round, actual retirement and device adapter checked, reset dispatcher checked)` |
| `Q903` | `ScalarAccessMarchidRead.v`, `ScalarAccessBoardExactPmaObservedMarchidRead.v` | Replay machine marchid reads by the four zero-source forms for every rd | Q900 | `INTEGRATED (actual matcher; reset dispatcher checked)` |
| `Q904` | `ScalarAccessBoardExactPmaCompressedMsipStoreRound.v`, `ScalarAccessBoardExactPmaObservedCompressedMsipStore.v` | Replay actual C.SD and C.SDSP writes to MSIP[0] | Q897 | `INTEGRATED (clocked round, actual retirement and device adapter checked, reset dispatcher checked)` |
| `Q905` | `ScalarAccessBoardExactPmaCompressedMsipWordStoreRound.v`, `ScalarAccessBoardExactPmaObservedCompressedMsipWordStore.v` | Replay actual C.SW and C.SWSP writes to MSIP[0] | Q902, Q904 | `INTEGRATED (clocked round, actual retirement and device adapter checked, reset dispatcher checked)` |
| `Q906` | `ScalarAccessMachineTrapCsrRead.v`, `ScalarAccessBoardExactPmaObservedMachineTrapCsrRead.v` | Replay machine medeleg, mideleg and mie reads with the four zero-source encodings and arbitrary rd | Q900 | `INTEGRATED (actual matcher checked, reset dispatcher checked)` |
| `Q907` | `ScalarAccessBoardExactPmaRawCompressedPagedSingletonStorePhysicalFaultSchedule.v` | Replay actual compressed STORE protection traps after successful paged singleton translation | Q893, Q901 | `INTEGRATED (exact matcher checked, reset dispatcher checked)` |
| `Q908` | `ScalarAccessMidelegMaskWitness.v` | Exhibit an actual Sail CSR write that clears LCOFI while source csr_write preserves it | Q906 | `INTEGRATED (both write results checked)` |
| `Q909` | `ScalarAccessBoardExactPmaRawCompressedSplitStoreAccessFaultSchedule.v` | Replay actual split STORE access faults, including low-fragment committed RAM writes and upper-fragment failure | Q901, Q907 | `INTEGRATED (split matcher checked, reset dispatcher checked)` |
| `Q910` | `ScalarAccessBoardExactPmaCompressedClintWordLoadOutcome.v` | Replay C.LW and C.LWSP reads of MSIP[0] and both 32-bit halves of each timer register | Q895, Q905 | `INTEGRATED (actual retirement and device adapter checked, reset dispatcher checked)` |
| `Q911` | `ScalarAccessBoardExactPmaRawCompressedStoreFaultSchedule.v` | Compute singleton versus split actual STORE fault route and cover access or page traps | Q896, Q907, Q909 | `INTEGRATED (unified matcher checked, reset dispatcher checked)` |
| `Q912` | `ScalarAccessMachineInfoRead.v`, `ScalarAccessBoardExactPmaObservedMachineInfoRead.v` | Replay machine mvendorid, mimpid and mconfigptr reads through four zero-source encodings | Q903 | `INTEGRATED (guarded actual matchers checked, reset dispatcher checked)` |
| `Q913` | `ScalarAccessMidelegGeneralMask.v`, `ScalarAccessMachineInfoResetGuards.v` | Derive the exact mideleg mask condition and establish the machine ID guards at reset | Q908, Q912 | `INTEGRATED (1748-source serial build checked)` |
| `Q914` | `ScalarAccessBoardExactPmaRawCompressedMisalignedStoreRetirementSchedule.v` | Replay actual successful misaligned compressed STORE with computed singleton or split geometry | Q911 | `INTEGRATED (actual matcher checked, reset dispatcher checked)` |
| `Q915` | `ScalarAccessBoardExactPmaCompressedTimerLoadOutcome.v` | Add actual C.LD and C.LDSP W8 reads of MSIP[0] to the exact device outcome relation | Q905, Q910 | `INTEGRATED (clocked replay and exact outcome checked, reset dispatcher checked)` |
| Q916 | ScalarAccessMidelegWrite.v, ScalarAccessMidelegImmediate.v | Guarded machine CSRRW / CSRRWI for mideleg | Q913 | INTEGRATED (actual observed retirement and labelled dispatcher checked) |
| Q917 | ScalarAccessMedelegWrite.v | Machine CSRRW / CSRRWI for medeleg | Q912 | INTEGRATED (actual observed retirement and labelled dispatcher checked) |
| Q918 | ScalarAccessMachineInfoResetScheduleGuards.v | Carry reset machine ID guards across explicit framed schedules | Q913 | INTEGRATED (schedule and reset specialization checked) |
| Q919 | ScalarAccessMidelegModify.v | Guarded machine CSRRS and CSRRC, including immediate forms, for mideleg | Q916 | INTEGRATED (actual observed retirement and labelled dispatcher checked) |
| Q920 | ScalarAccessBoardExactPmaRawObservedBaseRamRetirementSchedule.v | Replay typed base integer LOAD and STORE without a source fetch witness | Q914 | INTEGRATED (typed matcher and labelled dispatcher checked) |
| Q921 | ScalarAccessMedelegModify.v | Machine CSRRS and CSRRC, including immediate forms, for medeleg | Q917 | INTEGRATED (actual observed retirement and labelled dispatcher checked) |
| Q922 | ScalarAccessMieGeneralMask.v, ScalarAccessMieReachable.v, ScalarAccessMieWriteBody.v | Compare mie legalization under its reset-reachable old-value mask and replay actual CSR writes | Q912 | INTEGRATED (reachable old-value mask, actual write replay, and full build checked) |
| Q923 | ScalarAccessBoardExactPmaObservedBaseDataFaultOutcome.v | Replay typed paged LOAD, ordinary STORE and Bare LOAD faults | Q920 | INTEGRATED (actual fault matcher and labelled dispatcher checked) |
| Q924 | ScalarAccessMieModify.v | Replay machine mie CSRRS and CSRRC, including immediates | Q922 | INTEGRATED (actual set/clear matcher and labelled dispatcher checked) |
| Q925 | ScalarAccessBoardExactPmaObservedBaseClintWideLoad.v | Replay base LD reads of CLINT MSIP and timer registers | Q905, Q920 | INTEGRATED (actual device result and labelled dispatcher checked) |
| Q926 | ScalarAccessBoardExactPmaObservedBaseClintWordLoad.v | Replay base LW and LWU reads of the five CLINT word routes | Q910, Q920 | INTEGRATED (actual device result and labelled dispatcher checked) |
| Q927 | ScalarAccessSieRead.v, ScalarAccessBoardExactPmaObservedMachineSieRead.v | Replay machine SIE reads using reset-reachable mie | Q922 | INTEGRATED (actual read and labelled dispatcher checked) |
| Q928 | ScalarAccessSieWriteMask.v, ScalarAccessSieWrite.v | Compare SIE write legalization under reset-reachable mie | Q922, Q927 | INTEGRATED (legalization, generated write and readback checked) |
| Q929 | ScalarAccessSieWriteBody.v, ScalarAccessBoardExactPmaObservedSieWrite.v | Replay actual machine SIE CSRRW / CSRRWI | Q928 | INTEGRATED (actual observed write and labelled dispatcher checked) |
| Q930 | ScalarAccessSieModify.v | Replay actual machine SIE set and clear CSR forms | Q929 | INTEGRATED (actual observed set/clear and labelled dispatcher checked) |
| Q931 | ScalarAccessBoardExactPmaClintNarrowLoadFault.v | Pair unsupported byte and halfword CLINT load faults | Q925, Q926 | COMPILED (data-stage and served BusFault bridge; full macro pending) |
| Q932 | ScalarAccessMachineMisaRead.v, ScalarAccessBoardExactPmaObservedMachineMisaRead.v | Replay machine MISA reads through four zero-source encodings | Q924 | INTEGRATED (actual observed read and labelled dispatcher checked) |
| Q933 | ScalarAccessMachineMisaWritePointwise.v | Replay configured MISA CSR operations using pointwise register framing | Q932 | INTEGRATED (pointwise body, actual retirement and labelled dispatcher checked) |
| Q934 | BoardMstatusSdtPreservation.v, ScalarAccessBoardExactPmaObservedMachineMstatusRead.v | Replay machine MSTATUS reads using reset-reachable SDT and SD | Q932 | INTEGRATED (source reachability, actual read and labelled dispatcher checked) |
| Q935 | ScalarAccessBoardExactPmaObservedClintNarrowFault.v | Replay actual typed byte and halfword CLINT load faults | Q931 | INTEGRATED (typed clocked trap and fault-capable device outcome checked) |
| Q936 | BoardSstatusFixedPreservation.v, ScalarAccessBoardExactPmaObservedMachineSstatusRead.v | Replay machine SSTATUS reads using reset-reachable fixed fields | Q934 | INTEGRATED (reachable read, actual observed read and labelled dispatcher checked) |
| Q937 | ScalarAccessBoardExactPmaClintNarrowStoreFault.v, ScalarAccessBoardExactPmaClintNarrowCheckedWrite.v | Pair SB and SH CLINT access faults at data and checked-write phases | Q935 | COMPILED (data and checked-write phases passed) |
| Q938 | ScalarAccessMachineCounterenRead.v, ScalarAccessBoardExactPmaObservedMachineCounterenRead.v | Replay machine mcounteren and scounteren reads | Q936 | INTEGRATED (actual read, labelled dispatcher, and full build checked) |
| Q939 | ScalarAccessBoardExactPmaObservedClintNarrowStoreFault.v | Replay actual typed SB and SH faults at the CLINT device boundary | Q937 | INTEGRATED (typed clocked trap and fault-capable device outcome checked) |
| Q940 | ScalarAccessMachineSatpRead.v, ScalarAccessBoardExactPmaObservedMachineSatpRead.v | Replay machine SATP reads through the four zero-source encodings | Q938 | INTEGRATED (actual read, labelled dispatcher, and full build checked) |
| Q941 | ScalarAccessBoardExactPmaClintMisalignedWordLoadFault.v | Pair first-fragment LW failure at MSIP[0]+2 | Q935 | INTEGRATED (paired first BusFault and full build checked) |
| Q942 | ScalarAccessSatpWriteMask.v, ScalarAccessSatpWriteBody.v, ScalarAccessSatpModifyBody.v | Compare configured SATP write, set and clear for all mode fields | Q940 | INTEGRATED (mode and full-width fields, source retirement and Sail execute checked) |
| Q943 | ScalarAccessBoardExactPmaObservedClintMisalignedWordLoadFault.v | Recover actual LW and LWU typed first-fragment trap at MSIP[0]+2 | Q941 | INTEGRATED (typed Sail trap and served source fault checked) |
| Q944 | ScalarAccessBoardExactPmaObservedSatpWrite.v, ScalarAccessBoardExactPmaObservedSatpModify.v | Replay actual typed SATP CSR writes, sets and clears from reset | Q942 | INTEGRATED (actual observed retirement, exact boundary and labelled dispatcher checked) |
| Q945 | BoardSenvcfgSsePreservation.v, ScalarAccessBoardExactPmaObservedMachineSenvcfgRead.v | Replay machine senvcfg reads with reset-reachable SSE clear | Q938 | INTEGRATED (reachable SSE frame, actual read and labelled dispatcher checked) |
| Q946 | ScalarAccessBoardExactPmaObservedClintMisalignedWordLoadRound.v | Replay clocked LW and LWU first-halfword CLINT fault at MSIP[0]+2 | Q943 | INTEGRATED (typed clocked first-fragment trap and device dispatcher checked) |
| Q947 | ScalarAccessSenvcfgWriteMask.v, ScalarAccessSenvcfgWriteExact.v, ScalarAccessSenvcfgWriteBody.v, ScalarAccessSenvcfgModifyBody.v | Derive the reachable FIOM-only profile and compare all six Machine senvcfg write forms | Q945 | INTEGRATED (source reachability, legalization, write_CSR and all six instruction bodies checked) |
| Q948 | ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault.v | Generalize the first W2 BusFault to all five CLINT word aliases plus two | Q946 | INTEGRATED (paired physical and source paths checked) |
| Q949 | ScalarAccessMachineStimecmpRead.v, ScalarAccessBoardExactPmaObservedMachineStimecmpRead.v | Replay machine stimecmp reads from actual typed retirement | Q945 | INTEGRATED (targeted modules and labelled dispatcher checked) |
| Q950 | ScalarAccessBoardExactPmaClintMisalignedWordLoadFaultRound.v, ScalarAccessBoardExactPmaObservedClintMisalignedWordLoadRound.v, ScalarAccessBoardExactPmaTimerOutcome.v | Replay first-halfword CLINT faults at all five word aliases plus two | Q948 | INTEGRATED (matched-fetch round, typed round, CLINT outcome and labelled replay checked) |
| Q951 | ScalarAccessBoardTrapCsrRound.v, ScalarAccessBoardSenvcfgWrite.v, ScalarAccessBoardExactPmaObservedSenvcfgWrite.v, ScalarAccessBoardExactPmaDataOutcomeSchedule.v | Replay FIOM-changing senvcfg writes from actual typed retirement | Q947 | INTEGRATED (shared round, actual observed matcher and generic and labelled schedule induction checked) |
| Q952 | ScalarAccessStimecmpWriteBody.v, ScalarAccessStimecmpModify.v, ScalarAccessStimecmpModifyBody.v, ScalarAccessBoardStimecmp*.v, ScalarAccessBoardExactPmaObservedStimecmp*.v | Replay six machine stimecmp write, set and clear operations | Q949 | INTEGRATED (instruction bodies and both clocked observed matchers and labelled replay checked) |
| Q953 | ScalarAccessBoardExactPmaClintWordPlusTwoStore*.v, ScalarAccessBoardExactPmaClintWordPlusTwoVirtualStore.v, ScalarAccessBoardExactPmaObservedClintWordPlusTwoStoreFault.v | Replay misaligned SW first-halfword CLINT faults across all five word aliases | Q950 | INTEGRATED (physical, virtual, clocked, observed, and labelled replay checked) |
| Q954 | ScalarAccessCounterenWriteExact.v, ScalarAccessCounterenWriteBody.v | Match machine mcounteren/scounteren write masks and CSRRW/CSRRWI | Q938 | INTEGRATED (paired writes, readback and instruction bodies checked) |
| Q955 | ScalarAccessSupervisorStimecmpRead.v, ScalarAccessBoardExactPmaObservedSupervisorStimecmpRead.v | Relate supervisor stimecmp CSR gates and replay accepted reads | Q949, Q952 | INTEGRATED (both guards, bodies and observed round and labelled replay checked) |
| Q956 | ScalarAccessCounterenModifyBody.v | Pair counteren set and clear operations | Q954 | INTEGRATED (source and generated set/clear instruction bodies checked) |
| Q957 | ScalarAccessSupervisorStimecmpFault.v, ScalarAccessBoardExactPmaObservedSupervisorStimecmpFault.v | Replay failed supervisor stimecmp reads with original instruction tval | Q955 | INTEGRATED (denial body, exact observed trap and matcher and labelled replay checked) |
| Q958 | ScalarAccessBoardTrapCsrRound.v, ScalarAccessBoardExactPmaObservedCounterenFetch.v | Extend the checked round and recover machine counteren served fetch | Q954, Q956 | INTEGRATED (shared 32-bit round, both decoders and typed fetch extraction checked) |
| Q959 | ScalarAccessBoardExactPmaCounterenWrite.v, ScalarAccessBoardExactPmaObservedCounterenWrite.v | Clock and replay both machine counteren CSRs from actual retirement | Q958 | INTEGRATED (all six forms checked through actual observed matcher and labelled reset replay) |
| Q960 | ScalarAccessStatusWriteSamples.v, BoardMstatusWriteProfile.v | Match reset status writes, configured MPP legalization and reset-reachable fixed old fields | Q936, Q938 | INTEGRATED (paired reset writes, stale-XS mismatch and fixed-field source invariant checked) |
| Q961 | ScalarAccessMenvcfgWriteMask.v, BoardMenvcfgFiomStcePreservation.v, ScalarAccessMenvcfgWriteBoundary.v | Check configured menvcfg writes and STCE latch compatibility | Q945, Q955 | INTEGRATED (arbitrary-value exact writing, reachable profile, Sv39/clock projections and sampled STIP frame checked) |
| Q962 | ScalarAccessMachineMenvcfgWriteBody.v, ScalarAccessMenvcfgWriteBoundary.v | Compose machine menvcfg access, exact read and CSRRW/CSRRWI writeback | Q961 | INTEGRATED (source retirement, generated execution and latched post-state relation checked) |
| Q963 | ScalarAccessSstatusWriteLift.v | Reduce arbitrary sstatus writes to the configured mstatus legalizer | Q960 | INTEGRATED (arbitrary-input mask, source legalization and generated lift checked; symbolic generated mstatus core remains) |
| Q964 | ScalarAccessMenvcfgWriteBoundary.v, ScalarAccessBoardTrapCsrRound.v, ScalarAccessBoardMenvcfgWrite.v, ScalarAccessBoardExactPmaObservedMenvcfgWrite.v | Clock and replay machine menvcfg writes with the effective latched source state and projected control frame | Q962 | INTEGRATED (clocked and typed observed adapters passed; labelled reset replay checked) |
| Q965 | ScalarAccessMstatusWriteFields.v, ScalarAccessMstatusWriteSd.v, ScalarAccessMstatusWriteLegalize.v | Prove generated symbolic mstatus and sstatus legalization under the reachable fixed profile | Q960, Q963 | INTEGRATED (arbitrary-word fields, SD, and actual configured legalizer runs checked) |
| Q966 | ScalarAccessBoardExactPmaClintWordOddOffset*Fault.v, ScalarAccessBoardExactPmaClintWordMisaligned*Data.v | Replay first-byte CLINT LW/LWU/SW faults at the five word aliases plus one and plus three | Q950, Q953 | INTEGRATED (source, physical, clocked, observed and device adapters checked; labelled reset replay checked) |
| Q967 | ScalarAccessMenvcfgModify.v, ScalarAccessMenvcfgModifyBody.v | Pair latched menvcfg set/clear instruction bodies | Q962 | INTEGRATED (all forms checked and used by Q964) |
| Q968 | ScalarAccessMachineMenvcfgRead.v, ScalarAccessBoardExactPmaObservedMachineMenvcfgRead.v | Replay the four machine menvcfg zero-source reads with the full control frame | Q962 | INTEGRATED (actual observed matcher checked; labelled reset replay checked) |
| Q969 | ScalarAccessMachineStatusWriteBody.v, ScalarAccessMachineStatusWriteHart.v | Pair arbitrary machine mstatus/sstatus CSRRW/I with related hart and source retirement | Q965 | INTEGRATED (source retirement, generated execution and full hart relation checked) |
| Q970 | ScalarAccessBoardTrapCsrRound.v | Add checked status CSR clock target without changing legacy trap APIs | Q969 | INTEGRATED (CSRRW/I from actual observed retirement and labelled reset replay checked) |
| Q971 | Compressed CLINT word LOAD | Extend offset-derived CLINT LW trap replay to C.LW/C.LWSP | Q966 | INTEGRATED (C.LW/C.LWSP clocked, observed and labelled replay checked) |
| Q972 | ScalarAccessMachineStatusModifyBody.v, ScalarAccessBoardExactPmaObservedStatusModify.v | Exact mstatus/sstatus set and clear round from actual typed retirement | Q969, Q970 | INTEGRATED (register and immediate forms, zero-source rule and labelled reset replay checked) |
| Q973 | ScalarAccessBoardExactPmaCompressedClintMisalignedWordStoreRound.v, ScalarAccessBoardExactPmaObservedCompressedClintMisalignedWordStore.v | Exact C.SW/C.SWSP misaligned CLINT word faults | Q966 | INTEGRATED (physical route, clocked round, exact device label and labelled reset replay checked) |
| Q974 | ScalarAccessMcountinhibitRetiredState.v, ScalarAccessMachineMcountinhibitWriteBody.v, ScalarAccessBoardExactPmaObservedMcountinhibitWrite.v | Clock mcountinhibit writes with pre-write IR and post-write CY | Q973 | INTEGRATED (CSRRW/I from typed actual retirement checked; labelled reset replay checked) |
| Q975 | ScalarAccessMachineMcountinhibitRead.v, ScalarAccessBoardExactPmaObservedMachineMcountinhibitRead.v | Replay mcountinhibit zero-source reads | Q973 | INTEGRATED (all four forms checked; labelled reset replay checked) |
| Q976 | ScalarAccessBoardExactPmaClintW8SubwordLoadSource.v, ScalarAccessBoardExactPmaObservedClintW8SubwordLoad.v | First-fragment W8 CLINT faults at six subword offsets | Q966 | INTEGRATED (source, physical, clocked, observed and device outcome checked; labelled reset replay checked) |
| Q977 | ScalarAccessBoardExactPmaClintW8PlusFourLoadSource.v, ScalarAccessBoardExactPmaClintW8PlusFourLoadFault.v, ScalarAccessBoardExactPmaObservedClintW8PlusFourLoad.v | Replay LD plus four with exact MMIO success-before-fault trace | Q976 | INTEGRATED (source, generated physical, clocked and typed replay checked) |
| Q978 | ScalarAccessMachineCounterRead.v, ScalarAccessBoardExactPmaObservedMachineCounterRead.v | Exact pre-retirement mcycle/minstret zero-source read replay | Q974 | INTEGRATED (all four forms and labelled reset dispatch checked) |
| Q979 | ScalarAccessMachineMcountinhibitModifyBody.v, ScalarAccessBoardExactPmaObservedMcountinhibitModify.v | Exact mcountinhibit set/clear from actual retirement | Q974 | INTEGRATED (all four forms and labelled reset dispatch checked) |
| Q980 | ScalarAccessBoardExactPmaMmioTraceReplay.v, ScalarAccessBoardExactPmaLabelledMmioTraceReplay.v | Keep the ordered MMIO list in the labelled reset replay | Q977 | INTEGRATED (exact trace schedule and extended reset dispatch checked) |
| Q981 | Machine counter write bodies | Match mcycle/minstret CSR writes and retirement accounting | Q978 | CLAIMED (senvcfg; explicit minstret suppression under study) |
| Q982 | CLINT SD subword store faults | Pair announce checks and the first rejected byte/halfword | Q976 | CLAIMED (clint; data stage in progress) |
| Q1021 | Packed pmpcfg0 and pmpcfg2 board replay | Extend paired CSR writes to exact observed replay | Q1020 | INTEGRATED (matched, typed, observed and labelled CSRRW/I checked) |
| Q1022 | Indexed pmpaddr board replay | Extend pmpaddr0 to all sixteen entries with the slot 16 guard | Q1020 | INTEGRATED (indexed body, matched and typed rounds, labelled replay checked) |
| Q1023 | Odd halfword CLINT window | Extend the source fragment proof to the CLINT aperture | Q1020 | INTEGRATED (source through typed observation and labelled reset dispatch checked) |
| Q1024 | Slot 16 trace preservation | Carry the backing guard through framed or safe configuration writes | Q1020 | INTEGRATED (exact reset and finite safe-trace schedules checked) |
| Q1025 | Packed pmpcfg set/clear | Check both banks and four register/immediate forms | Q1021 | INTEGRATED (all four forms in both banks through labelled reset dispatch checked) |
| Q1026 | Indexed pmpaddr set/clear | Check all sixteen addresses and zero-source read behavior | Q1022 | INTEGRATED (typed clocked observation and both reset replay targets checked) |
| Q1027 | CLINT W4/W8 split window | Generalize first W1/W2 fault handling across the aperture | Q1023 | INTEGRATED (source, generated physical, clocked observation and both reset replays checked) |
| Q1028 | PMP CSR privilege faults | Match S/U rejection of implemented machine PMP CSRs | Q1021, Q1022 | INTEGRATED (typed clocked observation and both reset replay targets checked) |
| Q1029 | Shared PMP clocked round | Reuse the same proved fetch/retire wrapper across PMP writes and modifications | Q1021, Q1022, Q1025 | INTEGRATED (shared round and all four specializations checked) |
| Q1030 | Unimplemented PMP CSRs | Check RV64 parity and configured PMP entry bounds on invalid addresses | Q1028 | INTEGRATED (typed clocked observation and both reset replay targets checked) |
| Q1031 | Compressed CLINT split window | Lift the W1/W2 first-fragment fault result through typed C.LW/C.LD/C.SW/C.SD and SP forms | Q1027 | INTEGRATED (matched-fetch, typed observation, and both reset replays checked) |
| Q1032 | Safe packed PMP traces | Certify safe slot 16 events in actual pmpcfg0 and pmpcfg2 write traces | Q1024 | INTEGRATED (register and scalar-board handlers checked) |
| Q1033 | CLINT W4 routing | Classify accepted and rejected first W4 fragments across the CLINT window | Q1027 | INTEGRATED (W4 width classification and rejected transactions checked) |
| Q1034 | Typed packed PMP traces | Lift packed configuration event safety to actual typed CSR instruction bodies | Q1032 | INTEGRATED (all six typed forms checked) |
| Q1035 | CLINT split W8 first word fault | Prove source and generated Sail stop on a rejected first W4 fragment | Q1033 | INTEGRATED (base and compressed ordered reset replay checked) |
| Q1036 | CLINT split W8 ordered prefix | Classify accepted first W4 and rejected second W4 routing | Q1033 | INTEGRATED (accepted-first bus traces and base/compressed matched-fetch rounds checked) |
| Q1037 | Active Sail trace safety | Compose certified fetch, dispatch, decode and execution traces across the base active shell | Q1034 | INTEGRATED (active shell and canonical tick suffix checked) |
| Q1038 | Interrupt phase trace safety | Certify register effects in breakpoint reentrancy and interrupt dispatch | Q1037 | INTEGRATED (canonical reentrancy and zero-mie dispatch checked) |
| Q1039 | CLINT split W8 second PMP denial | Check the successful read prefix and the empty store trace when the second W4 permission denies | Q1036 | INTEGRATED (base and compressed ordered reset replay checked) |
| Q1041 | Sail retirement trace safety | Extend certified active and interrupt-update fragments through successful try_step retirement | Q1038 | INTEGRATED (successful try_step and actual scalar-handler trace checked) |
| Q1043 | Pending interrupt trace safety | Certify the board read_mip and update_mip phases | Q1041 | INTEGRATED (read_mip, update_mip and Machine pending-set dispatch checked) |
| Q1049 | CLINT W8 first PMP and general store denial | Cover first PMP denial anywhere inside the aperture and second PMP store denial independent of register decode | Q1039 | COMPILED (source and Bare virtual paths checked for first denial and generalized second store denial; ordered replay in check) |
| Q1050 | Clocked packed PMP event safety | Compose actual CSR, fetch, interrupt and retirement trace certificates | Q1043 | COMPILED (exact aligned and split RAM fetch and packed clock composition checked) |
| Q1051 | Certified slot 16 schedule | Discharge each round's input and trace obligations from the invariant established by earlier rounds | Q1050 | COMPILED (generic schedule and exact ordered reset replay checked) |
| Q1052 | Narrow CLINT split PMP denial | Extend first-load and any-fragment store PMP-denial coverage to W1/W2 native chunks | Q1049 | COMPILED (store source and generated physical checked; downstream in check) |
| Q1053 | Indexed PMP address event safety | Certify actual CSR read/modify/write events and clocked instruction rounds for every implemented address | Q1050 | COMPILED (all six forms checked with certified fetch) |
| Q1054 | Retired CSR schedule certificate | Construct the actual successful retirement and clocked traces from checked active-phase certificates | Q1051, Q1053 | COMPILED (generic retirement and exact board CSR certificates checked) |
| Q1055 | Exact narrow CLINT split classification | Derive the PMP/device-fault branch from the split geometry and permissions | Q1052 | INTEGRATED (ordinary and compressed load/store classification checked in ordered replay) |
| Q1056 | Exact W8 CLINT branch classification | Resolve PMP checks and W4 device routing for ordinary and compressed load/store | Q1049, Q1055 | INTEGRATED (ordinary and compressed load/store classification checked in ordered replay) |
| Q1057 | Typed exact-board PMP CSR certificates | Derive the schedule certificate for all packed and indexed CSR forms | Q1054 | COMPILED (typed certificates checked) |
| Q1058 | Canonical PMP CSR replay certificates | Construct the active phase and certified reset schedule from actual Sail phase runs | Q1057 | INTEGRATED (canonical typed phases derive labelled input and guard-threaded reset replay) |
| Q1059 | CLINT aligned PMP denial | Match aligned ordinary and compressed operations whose PMP check denies the access | Q1056 | INTEGRATED (ordered empty-device trace and exact trap address) |
| Q1060 | CLINT split geometry | Classify ordinary and compressed misaligned widths from the aperture and alignment | Q1055, Q1056 | INTEGRATED (ordinary and compressed geometry-only classifiers and ordered dispatcher) |
| Q1061 | CLINT aligned device rejection | Match allowed PMP checks followed by native device rejection for unsupported widths or offsets | Q1059 | INTEGRATED (ordinary and compressed native load/store rejection classification in ordered replay) |
| Q1062 | PMP denied-trap event certificates | Derive slot 16 event safety for typed illegal CSR execution and nonretiring rounds | Q1058 | COMPILED (Machine and Supervisor trap wrappers and the exact Machine unimplemented round checked) |
| Q1063 | CLINT aperture edge PMA faults | Derive denial before any device transaction when a scalar access crosses an aperture edge | Q1060 | INTEGRATED (ordinary and compressed load/store in ordered reset replay) |
| Q1068 | CLINT native register success | Derive the register and ordered transaction from the decoder for ordinary and compressed load and store | Q1061 | INTEGRATED (all four observed matchers) |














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
1. Check active builds and section 4 claims before starting a new batch.
2. Compare `git status --short`, the proof roster and the files on disk.
   Verify the intended source and its downstream consumers. A cached object
   alone does not establish that the current source builds.
3. Follow section 1 for the compiler, resource limits and project generation.
   The former 3.5 GB virtual memory cap can prevent Sail imports.
4. Record successful single-file checks separately from a full project build.
   Check the target signature and assumptions before reporting closure.

## Historical implementation notes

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

### Q47 Architectural PMP table and reachability

`ScalarAccessPmpTable.v` derives all per-entry matches used by the
generated scan from `R_pmp` and the configured address bound. It covers
OFF, TOR, NA4 and NAPOT for representable byte counts. The earlier W8
Sv39 proof uses the same generalized entry proof.
`PmpAddressPreservation.v` preserves the bound through CSR writes,
hart steps, clean macros and all initialized board executions.
`SailScalarPhysicalBusEmbed.v` reuses native physical effects and
register/RAM runs with the scalar physical handler, including the
derived PMP scan.

### Q48 Translated scalar RAM reads

`ScalarAccessReadLoop.v` follows the actual generated successful
checked-read loop over any positive number of chunks.
`ScalarAccessReadPacking.v`, `ScalarAccessReadRam.v` and
`ScalarAccessReadBytes.v` connect its consecutive slices to exact
little-endian RAM bytes, including raw widths 3, 5, 6 and 7.
`ScalarAccessCheckedRamRead.v` derives the actual checked physical
read from PMA/split and per-chunk guards.

`scalar_translated_ram_range_agrees` in
`ScalarAccessTranslatedRamRead.v` supplies those guards from the source
permission checks, related PMA/PMP tables, and exclusion of MMIO.
Given matching translations to one physical range, it runs the
generated translated read, constructs the source range reduction and
RAM bus execution, and returns the same bytes. It compares payloads
when Sail uses a single nonstandard-width request and the source
normalizes the bytes to natural widths. The protection-denial
composition also connects the corresponding checked physical faults
to source Bare range faults.

### Q49 Finite Sail outcome observations

`ScheduledOutcomeUniqueness.v` gives a unique list of decoded
architectural outcome labels for a fixed finite Sail boundary schedule
when every boundary has such an outcome.

### Q50 Translated scalar RAM writes

`ScalarAccessWriteAnnounce.v` follows the complete generated address
announcement loop. `ScalarAccessWriteLoop.v` follows the generated
write loop, which checks PMP for each chunk before writing it.
`ScalarAccessWritePacking.v`, `ScalarAccessWriteRam.v` and
`ScalarAccessWriteBytes.v` relate generated requests of 1 through 8
bytes to exact little-endian writes and successive RAM prefixes.
`ScalarAccessCheckedRamWrite.v` composes those prefixes through the
whole physical write loop. The load and store range proofs use the
same PMP table argument.

`scalar_translated_ram_store_range_agrees` runs Sail's actual
translation, address announcement and checked data write. Given
matching translations to one ordinary physical range, it establishes
the source range reduction and proves that draining its buffer reaches
the exact Sail RAM map.

### Q51 Virtual scalar read

`ScalarAccessVirtualRead.v` follows the actual `vmem_read_addr` entry
point when it selects a single fragment. It retains the pre-trigger
privilege read, paging-test trace, translated read, and post-trigger
privilege read. The caller supplies the corresponding trigger and
misalignment branches. RAM load and store source prepend lemmas retain
the order of the first fragment and the rest of the access, including
source executions where the next translation faults.

### Q52 Virtual scalar RAM access

`ScalarAccessVirtualRamLoad.v` and `ScalarAccessVirtualRamStore.v`
use the actual Sail paging check and source singleton geometry to
compose both sides through `vmem_read_addr` and `vmem_write_addr`.
`ScalarAccessVirtualRamReadSplit.v` composes successful translated
read fragments through the two-fragment entry point with exact
little-endian assembly, ordered source transaction traces and RAM
bus executions. It takes the related fragment runs as input.

### Q53 Scalar instruction execution and retirement

The explicit virtual entry lemmas lift the actual transformed-address
check into the virtual load/store. The execution lemmas connect these
runs to generated `execute_LOAD` and `execute_STORE`. The load
destination lemma extends the exact source bytes and relates the two
integer register files after the write. The active shell permits fetch
and decode to update Sail state and preserves the pre-fetch privilege
in the instruction metadata. The scalar-board macro closes a successful
active body through actual `try_step` and the scheduled clock tick,
including bodies that change RAM.

### Q54 Paired integer load and store macros

`ScalarAccessLoadMacro.v` and `ScalarAccessStoreMacro.v` pair real source
fetch and data transactions with the actual Sail instruction macro,
including retirement, the clock tick and the resulting PC and integer
registers. The store conclusion shares final RAM after source drains.
The proofs take matching fetch, interrupt and virtual-access evidence.
Given related instruction-body boundaries and matching counter gates,
`ScalarAccessRetiredState.v` carries full `R_hart` through PC commit,
retirement accounting, dispatch and the clock tick.

### Q55 Split stores and first PMP denial

`ScalarAccessVirtualRamStoreSplit.v` composes successful translated
store fragments through the virtual entry point. The second translation
runs on the exact RAM left by the first fragment, and source drains are
ordered before the second translation. The Sail virtual loop also
propagates a second-fragment error from that intermediate state.
`ScalarAccessWritePmpFault.v` follows the complete announcement prefix
and returns the first denied chunk's physical address before data writes,
given the checked PMP outcomes for the prefix and denied chunk.

### Q56 Related access setup

`ScalarAccessAddressing.v` derives the generated effective privilege for
ordinary scalar accesses with legal MPP and MPV zero. It produces the
source register-plus-offset address when pointer masking is off.
`ScalarAccessPaging.v` executes the generated paging query over the
related RV64 SATP and extension state, and `ScalarAccessSetup.v` combines
these results with the actual access-info computation. Reachable source
SATP always has MODE 0 or 8. Reachable MSTATUS has legal MPP and
MPV zero, which supplies the effective privilege premises.
`ScalarAccessLoadState.v` preserves all of `R_hart` across the matching
integer register update, including x0. `ScalarAccessAlignedSource.v`
constructs the exact source singleton transactions with any translator
that supplies the stated successful translation.

### Q57 Scalar fault addresses

`ScalarAccessWritePmpDeniedRun.v` derives the first denied chunk and
all earlier successful generated checks from related PMP tables.
`ScalarAccessPmpRangeFault.v` uses these runs and the related ordered
PMA regions to pair the source fault with the actual failed Sail
announcement. The source trace contains
the translation and Sail RAM stays unchanged. `ScalarAccessFaultAddress.v`
computes the source virtual fault address on the Sail paged path. It
composes the generated trap run through translated physical load and store
faults.

### Q58 Paged store trap and nonretiring postlude

`ScalarPagingProfilePreservation.v` derives the scalar paging register
premises from a reachable source hart and `R_hart` for that hart.
`ScalarAccessVirtualStorePmpFault.v` pairs one paged virtual store's
first PMP denial through the actual generated virtual entry point.
The proofs agree on the store-access cause and exact faulting virtual
address and preserve RAM. `ScalarAccessTrappedMacro.v` composes actual
context transformation, exception handling and next-PC writes through
`try_step` and the scheduled clock. It checks final PC and unchanged
`minstret`.

### Q59–Q61 Active observations and load/store faults

The active Sail run fixes the architectural observation of the full macro.
`ScalarAccessStoreTrapMacro.v` pairs this observation with the source
STORE fault and its fetch, data and drain bus transactions. The generated
machine exception handler delivers access and page faults with the same
trap CSR updates, privilege and target as source `apply_trap`, given the
machine-target and CSR premises.

The actual generated physical read runs the permitted PMP chunks and
stops at the first denial. The source prefix reads are derived from the
RAM partition, and the one-fragment Sv39 load reports the same cause and
virtual address through the actual generated virtual entry.

### Q62–Q64 Clocked trap handlers, translation faults and CLINT

A generated active LOAD can report the actual virtual read exception.
The paired LOAD fault macro records the source fetch and data transactions
and observes the same fault on Sail. The machine and delegated supervisor
handlers cover load and store access and page faults. Each clocked macro
preserves `minstret` and agrees on PC, privilege and the target trap CSRs
under the body-state and handler premises.

One-fragment translation faults from corresponding source and generated
walks propagate through the actual scalar load and store entry points.
The PTE-read embedding places preexisting checked Sv39 walk runs in the
scalar board handler without changing their traces. The successful RAM
prefix before a denied load PMP chunk follows from the generated access
partition and board bounds.

For hart zero, actual Sail CLINT `mtime` dispatch matches the source
board MMIO observation for the 64-bit timer read and for the 32-bit
reads of both halves. Other internal MMIO calls remain open.

### Q65–Q68 Checked Sv39 execution and further scalar closure

`Sv39EquivPteBusTrace.v` proves source executability of the projected
PTE read trace. Under matched walk evidence, canonical Sv39 load and
store faults reach both actual virtual entry points with the same cause
and virtual address. The checked success path runs on the scalar board
for both TLB hits and misses. On a miss it preserves `R_hart` and the
TLB relation across the source and Sail fills.

The PMP-denied virtual load derives its source read prefix from the RAM
bounds and denied check. The aligned load and store adapters recover the
legacy source operations from the same PMA and PMP range evidence. The
aligned virtual load pairs an actual generated read with the source
instruction memory relation and appends the checked PTW trace. With
matching clock filtering, a machine-origin trap to M preserves the full
`R_hart`. The actual generated pointer-masking lookup returns zero when
the participating fields are disabled.

`ScalarAccessPagedFetch.v` compares actual Sail base instruction fetch
with the source two-halfword fetch under matching translation and
instruction access premises. It preserves the source PTW and fetch
transactions and allows the generated fetch to update its TLB. The
actual CLINT dispatcher also agrees on W8 reads and writes of hart zero's
`mtimecmp`, including the written source state and transaction value.

### Q69–Q72 Aligned instruction macros and direct fetch

The aligned LOAD and STORE macros derive the generated address and RAM
access from shared translation, permission and PMM register evidence.
The paired STORE drains the source buffer into the same final RAM. Under
matching cycle and retirement gates the resulting hart states satisfy
`R_hart`.

A successful direct low-half fetch provides the translation used by the
high half on the same page. Its high-half lookup is a hit, and the Sail
word read follows from the actual executable PMA and PMP checks. Page
translation preserves the alignment of all supported scalar widths.

Canonical walk faults carry the exact generated context, including its
exception metadata. The LOAD and STORE active wrappers expose the actual
offset update. The CLINT dispatcher also matches the source W4 read of
hart zero's MSIP and its board observation.

### Q73–Q75 Routed canonical data traps and fetch premises

The paired LOAD and STORE canonical walk-fault macros retain source
fetch and PTW bus transactions, execute the actual generated scalar
instruction, and route the exact exception to M or S before the clock.
They agree on the architectural fault label, PC, privilege and `mstatus`.
Under the matching cycle filter, the full `R_hart` holds for delegated S
traps and all nondelegated M traps, including M deliveries from U or S.
The exact direct-hit adapter returns the matching cached translation
without PTW reads.

The fetch PMA lemma derives Sail's selected executable region from the
related table and source W4 executable access. Successful direct and
relaxed source translations preserve scalar address alignment. The
actual CLINT W4 MSIP write also agrees on the updated source device state
and observed board transaction.

### Q77–Q78 Misaligned RAM effects and direct misses

The single- and two-fragment adapters connect the paired misaligned RAM
relations to the source instruction memory entry points. A split STORE
commits the low fragment before its high-page walk. On a cross-page LOAD
with a failing high translation, the successful low read and low TLB
update remain visible and the two models report the high virtual address.
The generated split read also stops at a fault in its first fragment.

Aligned load and store PMP denials stop at the translated access start
and report the source virtual address without changing RAM. A checked
Sail TLB miss yields the source exact direct fill even when the relaxed
set representation would retain a colliding entry. Its PTW trace remains
executable on source RAM, and both source TLB updates preserve `R_hart`.

### Q79 Committed cross-page faults and register framing

A cross-page STORE with a failing high translation retains its committed
low bytes. Both high walks start from the updated RAM, including when a
walk reads bytes written by the low fragment. The successful Sv39
translation witnesses expose their unchanged non-TLB register frame.
The counter gates follow from this frame, sampled privilege and configured
filters, including when the LOAD writes its destination. PMA denial
runs the generated priority checks for effective U, S and M and returns
an access fault at the starting physical address.

The aligned frame macros use a related post-IRQ state and the unchanged
non-TLB register frame of fetch and data translations. They construct
the related body state, final next PC, actual breakpoint reentrance run,
and both clock gates from the configuration filters. The corresponding
source and Sail instruction and bus premises remain explicit.

### Q80–Q82 Framed aligned steps and exact direct fill

When the sampled interrupt registers agree and the source selects no
interrupt, actual generated dispatch returns none. The configured boot
state establishes matching PMA lookup for instruction fetch, data and
page-table reads. The paired virtual LOAD and STORE PMA denial paths
report the matching access fault and leave RAM unchanged.

The actual Sv39 miss selects the same TLB slot as the source direct
fill. Both directions of the slot-indexed entry relation and source
entry validity follow across the fill. A PMP grant for a full access
also grants each nonempty subrange.

### Q83–Q84 Board inputs, fetch permissions and runner foundations

A fetch-word permission on the fixed configured platform grants both
source halfwords. The concrete board's RAM interval selects source RAM
PMA for loads, stores and PTE reads. The actual generated interrupt
update derives all six supported observations from related board
devices and the stated software IRQ frame, preserving `R_hart`.

The runner schedule theorem composes local hart and DMA simulations with
the terminal CLINT tick and implements UART output as its own machine
step. On the Sail board, the pending local simulation is for hart zero.
Fast RAM loads, stores and word/doubleword AMOs match the relational bus
with nonwrapping ranges. Missing, waiting and interrupt-taking harts
have checked local runner witnesses.

### Q85–Q86 Direct translation and executable instruction paths

The direct cache relation combines both slot directions, uniqueness,
entry validity and S-stage purity. Generated reset establishes it,
canonical hits derive their exact Sail entry, and an actual miss
preserves the relation across its fill. Ordinary Bare fetch, load and
store translate identically at every effective privilege. Noncanonical
Sv39 addresses and cached permission denials agree on the fault cause
and virtual address. The concrete board fetch adapter uses the source
RAM geometry and the actual Sail PMA register, given W4 PMP and JSON
PMA permission.

Given related bus reads, the executable walker and translator preserve
the exact page-table-read trace, fault, and inherited global bit. The
runner and source fetch return the same instruction or fault; on
success, the source additionally populates its I-cache. For upper
immediates, jumps, branches, integer ALU, multiply/divide, bit
manipulation and illegal decode, a permitted silent cache clear
restores the exact runner state relation. The active instruction
proofs start with an empty store buffer and I-cache.

### Q87–Q88 Concrete board scalar steps and cache maintenance

The source board's RAM aperture and Sail's configured PMA table both
grant contained ordinary data accesses. The aligned RAM proof accepts
the generated PMA result at the access address. Its source PMA result
is still checked separately. Both concrete board macros derive the IRQ
step from the related devices and software-held IRQ bits. The generated
data address is aligned because the matching direct translation
preserves the source alignment.

The board derives the separate source halfword and generated word
fetch permissions from the RAM interval and a W4 PMP grant. The
checked paged LOAD macro composes this actual fetch with decoded LOAD,
its corresponding data translation, the RAM operation and the clock.
The fetch and data translations and the PMM, PMP and counter profile
still appear as premises. The Bare board fetch has its own checked
path.

The actual reset fixture has a synchronized empty direct cache and
cleared clock filters. Generated S-stage flush retains the same
source entries and slot indices for all-address flushes and canonical
address filters, including ASID and inherited-global behavior.

### Q89–Q90 Successful board clocks and executable reads

The paged STORE macro derives the actual instruction fetch and decode,
then commits the drained source buffer to the same memory bytes. The
final LOAD and STORE witnesses relate the board CLINT and SIG state
after the shared clock, including unchanged interrupt-generator pins.

The concrete runner's read routes match the relational Sail board for
ROM, CLINT, SIG, RAM and unmapped requests. This supplies the route
premises for the walker, fetch and ordinary data reads. The legacy
scalar load comparison includes store-buffer forwarding in RAM and
ordinary IO with an empty buffer. Misaligned scalar policy and executable
store coverage remain separate runner obligations.

The assumptions audit closes the direct-cache reset and entry
selection, actual IRQ materialization, runner RAM, walker, translation,
fetch and board read-routing theorems under the global context. The
Sail translation and fetch wrappers checked in the audit inherit
`plat_term_write`. The aligned instruction macros inherit generated
Sail declarations, and the runner Hart/system theorems checked in the
audit also inherit the stock Flocq and classical-library declarations.
The new proof files contain no custom axioms.

### Q91–Q92 Source board schedules and runner instruction execution

The source paged aligned LOAD and STORE macros now realize actual
`sys_step` schedules when the input has only hart zero and no forced WFI
exit. The route proof lifts the PTW and data reads or drained stores
with the same responses. The schedule executes the architectural
boundary, drains its buffer, and ticks the CLINT, reaching the same
source state used by the final device relation. Source reachability
supplies the one-hart, paging, SATP, MSTATUS and PMP address invariants.

The Bare LOAD macro constructs the actual initial fetch and data
translation from the Bare profile and configured RAM permissions. It
keeps the explicit scalar controls, executable instruction bytes and
associated placement/permission premises.

The runner's legacy LOAD and STORE witnesses compose with the actual
fetch and preserve the linked source system state after an I-cache
clear. The STORE proof includes RAM enqueues, load/store translation
and permission faults, and a generic single IO transaction when there
is no buffered drain to perform.

### Q93–Q94 Cache-driven fetch and runner rounds

The direct cache chooses the same checked Sail lookup and source
translation. Successful hits use the related cached entry. Successful
misses use matched checked walks and update the same slot. The
concrete paged fetch can obtain its low translation from these
branches. The actual Bare LOAD and STORE macros derive both fetch
and data translation without supplied Sail run witnesses.

After successful aligned paged or Bare LOAD/STORE, the known cache
relation survives retirement and the clock. The configured PMA table,
HTIF register, pointer-masking CSRs, counter filters and software-held
interrupt bits remain related for the next boundary.

Runner ordinary integer, fetch-fault, legacy LOAD and legacy RAM STORE
cases now match the corresponding actual system rounds with a CLINT
tick. Each executable RAM drain has the exact source byte-write effect
and commits the buffer tail. The repeated whole-system drain theorem
accounts for one timer tick in each executable round.

### Q95–Q96 Source-derived walks and runner range loads

Actual board PTE reads follow from the source RAM transaction and
related PMP, the generated PMA table and the HTIF exclusion. Under
these checks the source walk constructs the generated walk and
preserves the PTE-read trace. Source Bare translations and Sv39
hits and successful misses determine the generated result and cache.
For paged aligned LOAD and STORE, the macro constructs the generated
low fetch and data translations from source direct translations and
RAM traces. The LOAD endpoint also establishes the reusable board
boundary relation.

Actual generated PTE reads deny access on the checked PMP and PMA
paths with an empty read trace. Under paired read, denial and aligned
leaf classification premises, an executable source fault walk supplies
the corresponding generated fault path and source cause. The runner
range LOAD proof preserves the ordered trace and fault address through
translation, permission and bus failures, including earlier successful
reads when a later chunk faults.

### Q97–Q99 Translation faults, paired schedules and relaxed inclusion

Direct source faults construct an actual generated translation at
noncanonical addresses, cached denials and failing walks. The outcome
preserves the source cause and virtual address, and the projected PTE
read trace matches the source trace. At aligned leaves, the generated
ordinary permission check determines permission failure independently
of A/D. When it succeeds but the source combined permission check
fails, the proof derives the missing accessed or dirty bit. The result
composes with the generated virtual LOAD and STORE functions for a
single fragment.

An allowed board PTE is inside the source RAM aperture, so a matching
source-board RAM walk has no failed PTE bus transaction. Board PMA
denials imply JSON PMA denials at the full 2 GiB aperture. A separate
lemma exhibits a fixed W8 PTE address for which denial reflection
fails with any smaller positive aperture.

The finite composition carries actual generated macro runs and their
step numbers, the source system schedule, and the post-boundary state
relation. The executable split STORE proof commits the low fragment
before the high translation, including when that translation faults.
The checked misaligned LOAD and STORE paths both lift to complete
runner rounds with a single board timer tick.

The relaxed hart reproduces each direct hart rule with the same
architectural outcome and bus event. The relaxed TLB can retain extra
entries while matching data and translations, including the second
fetch half or later scalar fragment. An internal eviction restores
the exact direct endpoint after the macro, with the same final bus
state and full transaction trace. The Sail-to-direct step required
to apply this to every generated run remains open.

### Q100–Q102 Paged ALU, fetch faults, runner atomics and device reads

For the six checked base ALU families, the source low translation
and RAM trace construct the generated paged fetch, decode, execute,
and clock. The theorem preserves the related hart, devices, direct
cache, configuration, and software interrupt bits, and returns
the paired board macro used by the finite composition. That
composition now takes the same FloatOps instance as its callers.

At a word-aligned PC, a source low translation fault supplies the
matching Sail fetch exception and active-step failure with its
precise cause and fault address. The generated fetch-trap wrapper
executes the complete non-retirement postlude and clock given the
actual exception-handler run. A separate transfer lemma applies
the direct-to-relaxed inclusion to any generated run from a covered
boundary by determinism.

The runner now accounts for FENCE, FENCE.I, WFI, SFENCE.VMA,
and LR/SC/AMO with matching source steps and actual one-tick
board rounds. The atomic proof includes the reservation-mismatch
SC path without a data transaction, as well as alignment,
translation, protection, and bus faults. The new LOAD composer
accepts a source device bus and generated virtual read, and the
source mtime W8 route has the exact singleton board MMIO trace.
The concrete generated virtual mtime access remains a premise of
the end-to-end LOAD composition.

### Q103–Q106 Split fetch, initialized boundaries and runner dispatch

The paged integer writeback proof is shared by the six base families,
MUL/MULH/MULHSU/MULHU/MULW, and the division and remainder
families. The M-extension decoder reads the actual preserved misa.M
bit. The proof carries the resulting related board state through the
same clock postlude.

A base instruction at a halfword boundary has two separately
translated W2 requests. Both physical halves can now be supplied
from source RAM walks even when they lie on different physical pages.
When the high translation faults, Sail reports its virtual address
and preserves the low translation's TLB update. A paired trap macro
uses the actual generated handler run as a premise.

The runner dispatcher selects the checked family for every current
instruction and scheduler branch. Its explicit coverage predicate
states the I-cache condition for successful fetch and the route
premises for scheduled drains and reached store or atomic requests.
The F/D proofs account for register destinations, FS and fflags,
NaN boxing, alignment and fault paths. The combined result gives an
actual executable round and a matching silent source schedule.

The initial board relation is established after the actual generated
reset fixture and explicit board register initialization for PMA,
CLINT, SIG, HTIF and software mip. For Sv39 on the board, the source
translation can be constructed from RAM for every address and
access, with either a successful result or the precise source fault.
The mtime path now covers the generated checked physical and
single-fragment virtual read, the exact source IO load, RAM-prefix
route composition, and the actual source hart-step plus CLINT
schedule. The end-to-end mtime instruction still needs the matching
generated setup and checked run premises composed at its boundary.

The general instruction-boundary theorem still needs to derive both
translations at each boundary, all remaining access and trap premises,
and the full relation at instruction-body outputs. Internal MMIO call
observations beyond the checked timer and MSIP operations remain open.

### Q107 Total translation and reflection

The source constructs direct Bare or Sv39 translation on the concrete
board, including its exact page-table read prefix. A successful Sail
translation matches that prefix, preserves all non-TLB registers and
returns the related direct cache. For the complete 2 GiB RAM aperture,
determinism also reflects any generated translation run to the source
result. Fault reflection includes the source exception code, original
virtual address, non-GVA flag and unchanged state. The configurable
smaller aperture still requires explicit PMA denial reflection.

### Q108–Q110 Runner execution from images and compressed retirement

`runner_sail_finite_exec_from_images` relates any finite execution
from the actual Runner initializer to source silent board steps from
the same boot DTB and contiguous RAM image. The remaining input
conditions are capacity for the DTB and RAM image and no address wrap.
The theorem proves the one-hart source schedule and full endpoint
relation, including devices. The proof discharges the store and atomic
route obligations, shows source buffers stay within RAM, and preserves
the empty Runner I-cache invariant.

The board integer writeback proof takes matched fetch and generated
execution premises. Its compressed instance checks the generated
ExecuteAs path and the two-byte PC advance, including a symbolic C.ADDI
corollary at either executable RAM alignment. At a word-aligned address
the Sail W4 read can have the same guest result as the source W2 read.
All PMP range boundaries are multiples of four, so the two footprints
select the same PMP entry. On a RAM aperture whose size is a multiple of
four, the low W2 range check also implies the W4 range check.

The reset fixture supplies the aligned, quiescent first boundary and
clear retirement counter filters. The mtime device proof derives its
generated W8 PMA check from the configured table. The end-to-end mtime
macro still needs the remaining generated access and setup premises.

### Q111–Q112 Ordinary fetch trap delivery and Bare integer retirement

The generated exception handler chooses M or delegated S from the
actual medeleg and privilege fields. The clocked macro returns the
matched cause, fault virtual address and full hart relation. The board
wrapper carries the direct TLB, controls, software mip and CLINT/SIG
state through the trap and one device tick.

For a matched Bare fetch at a word-aligned PC, a PMP denial or a fetch
from the concrete CLINT base produces the same synchronous instruction
access fault and leaves RAM unchanged. The source bus trace is empty
in these cases. The successful Bare adapter derives the actual W4
instruction fetch and pairs BaseALU retirement with the normal board
clock under the RAM and permission premises.

### Q113 Initialized integer and instruction-fence macros, and timer LOAD

A RAM image containing ADDI x0,x0,0 at the reset PC gives an actual
paired first instruction with the full boundary relation. The proof
derives the reset MISA.S and Bare, paging, PMP, interrupt and counter
conditions. The FENCE.I macro uses an actual generated instruction
barrier event, preserves the direct TLB, clears the source I-cache,
and runs the board clock. It applies to a matched base fetch and
includes explicit Bare and reset instances.

The Bare W8 mtime LOAD matches the exact source MMIO transaction,
Sail macro execution and source board tick. It still takes generated
access-info, address and virtual-read runs as premises. The generated
physical-read module derives the PMA check from the JSON register
table and exposes the remaining PMP and MMIO-readability premises.

### Q114 Translated instruction-fetch traps

Noncanonical addresses, denied selected TLB hits, and checked Sv39
walk failures now carry the actual S-stage exception context from
translation to fetch and the generated handler. The low translation
fault works at both aligned PC positions. A high-half translation
fault retains the first half's RAM fetch and direct TLB update and
reports the high-half virtual address. The board wrapper derives the
generated handler run, exact synchronous architectural outcome,
unchanged RAM, source schedule and full boundary after one clock.
The smaller RAM aperture uses the stated PMA denial correspondence.

### Q115 Read/write fence and concrete timer protection

The canonical FENCE rw,rw generates the actual read/write barrier
and retires at the board clock while retaining the related fetch cache.
The matched-fetch theorem applies to translated fetches, and a Bare
specialization constructs both source halfword reads and the actual
generated fetch. For mtime, the actual W8 readable-MMIO query returns
true for hart zero at the generated CLINT aperture. A matching source
PMP allow and the configured PMA table then construct the generated
checked physical read.

### Q116 Translated fetch protection and branch retirement

A successful direct translation can be followed by a generated fetch
protection fault and the actual M/S trap handler. The result retains
the translation's direct TLB update and its successful page-table
transaction prefix. The PMP denial comes from the source W4 query.
The PMA denial comes from the source W2 query for the full board
aperture, with the physical address width derived from the PTE bounds.

All six base branch conditions have a checked macro from matched
fetch, with the exact selected PC and the full clocked board relation.
The Bare instance constructs both sides' fetches from the encoded word.
Board macro chains now also project the actual Sail schedule with the
source mtime input and one tick per macro. The macro composition accepts
the generated waiting result.

For the concrete mtime load, the related privilege, CSR, paging and
pointer-masking profile now derives both actual address setup runs,
the disabled paging query, and the aligned single-fragment geometry.

### Q117 Relaxed board schedules, reachable MISA and active WFI

A direct silent source schedule on the Sail board lifts to relaxed
translation on the same board. Each hart step uses the same bus
transaction derivation, and a silent TLB eviction recovers the exact
direct board endpoint. The board chain theorem combines this with
the actual generated Sail schedule and final shared boundary.

Source system steps preserve the reset MISA value, including across
DMA and reservation snoops. Reachability and the hart relation yield
the Sail C and S flags needed for jumps and the active prefix. This
eliminates the target alignment difference for reachable JAL/JALR
executions with an otherwise matched instruction.

The Bare W8 mtime proof derives the complete generated virtual read
from related timer and hart state, pointer masking and paging
configuration, the source PMP result, and the installed PMA table.
The WFI entry adapter packages an exact source WFI-entry macro,
the generated waiting result after one clock, outcome observation,
and the final hart relation from matched fetch, update_mip, and active
body runs. Its broader board-state wrapper remains separate.

JAL and JALR share a checked board proof of the actual target PC,
exact link written to rd, one retirement clock, and full boundary
preservation. The Bare wrappers derive the actual fetch; the matched
fetch variants also apply to translated fetches. JALR evaluates the
target using the incoming rs1 even when rd aliases rs1.

The mtime instruction now has a complete matched-fetch board macro.
It constructs the actual virtual read and retirement, the singleton
CLINT transaction after the source fetch, the board clock, and the
full related endpoint. It takes the source effective machine
privilege and hart-zero identifier explicitly. For fixed externally
supplied macro inputs, generated schedules have identical per-step
states, memory, traces and waiting results.

### Q118 Covered schedule replay, FENCE.TSO and CSR writeback

An externally supplied generated schedule now has a board replay
theorem. The one-step coverage premise supplies a matching board
macro. Determinism identifies its exact generated states, memory,
waiting flags and traces with the supplied run. The complete prefix
replays with the board relation at every step and an exact source
endpoint under either direct or relaxed translation.

The FENCE.TSO word decodes to the actual generated instruction, whose
body emits exactly the TSO barrier. It shares the clocked board
retirement with the ordinary fence and has both matched and Bare
fetch variants. The generated CSRRW mscratch body preserves the
full hart relation, uses the incoming source value even if rd
aliases rs1, and follows the generated x0-dependent CSR read
behavior.

The Bare mtime instance constructs the source and generated fetch
from the actual instruction word in RAM, routes the source
transactions, and applies the full mtime LOAD macro. The WFI
postlude independently packages the final related board boundary
from a waiting instruction's generated state, preserving the
direct-cache, control and software-MIP relations across the clock.

A silent source I-cache eviction can precede a matched Sail-board
macro. It preserves the pre-instruction board relation and requires
no Sail step or time advance. The paired source CSRRW mscratch
constructor is also proved independently of its generated body.

### Q119 Board CSRRW and reachable return alignment

The machine CSRRW mscratch board macros construct the exact source
and generated retirement for rd=x0/x1 and arbitrary rs1. The
matched-fetch and Bare instances preserve the full board invariant
and give the exact PC, destination register, and mscratch value.
The generated writeback body also handles arbitrary rd once the
corresponding decode is supplied.

The source system preserves a clear low bit in both exception PCs
through CSR writes, traps, ordinary hart transitions, and device
or DMA routing. The proof covers direct and relaxed source profiles.
Together with the fixed reset MISA.C, this gives the MRET and SRET
alignment premises on both the reachable source state and the
related Sail state.

### Q120 Actual WFI entry and Zba register execution

The Bare WFI entry theorem derives the source and generated fetch
from the instruction word in RAM, executes the generated WFI body,
and preserves the full board relation through entry to waiting and
one clock tick. The assembly includes the exact labeled source entry
and real source board schedule. It supplies the board macro expected
by the finite schedule proof. A separate reset lemma derives the
generated counter filter conditions at the waiting endpoint.

The seven Zba register operations have a matched-fetch board macro.
The source encoder and decoder agree for every case and register
triple, and the actual generated decoder is checked symbolically
for SH1ADD. The other six board cases take generated decode evidence
as a premise. The shared committed-body retirement lemma handles
the installed target PC and counter accounting for exception returns.

The shared MRET/SRET body certificate composes the actual generated
execution, the exact next PC, the full hart relation at that PC
before counters, and the register frame needed by the board macro.

### Q121 Reset and paged WFI, complete Zba register decoding

A WFI word at the reset PC now reaches the complete related waiting
boundary from the real board initializer. The generalized WFI macro
also takes a matched translated fetch, retains its direct TLB
effects, and applies the actual active and waiting paths. The
word-aligned Sv39 wrapper constructs both source and generated
fetches from the source walk and the WFI word in RAM.

The generated Zba proof covers all seven register arithmetic
operations and arbitrary rs1, rs2 and rd. Three small decoder
modules isolate the generated branches for XLEN shifts, ADD.UW
and nonzero UW shifts. The unified decoder theorem ties each
encoding to its source and actual generated instruction.

The matched and paged WFI entry macros also relate the saved WFI
instruction and fallthrough PC, for later idle and wake rounds.
The generated shouldWakeForInterrupt query follows the source
pending mask after the actual board MIP update and retirement
sampling. The proof covers both a pending interrupt and the
all-clear mask.

Schedule replay also preserves a caller-supplied boundary invariant.
This lets a dispatcher carry the saved WFI state (or other reachable
profile facts) from one proof obligation to the next without changing
the generated schedule.

### Q122 Actual WFI idle and pending wake

The timed idle macro obtains the actual generated false wake
decision from the source pending mask, keeps the saved WFI state
and next PC, and advances the board clock while still waiting.
A pending interrupt derives the actual true wake decision
and retires the saved WFI at its exact next PC. Both paths
use zero source bus transactions, preserve the full board
boundary, and provide the real source schedule closure.

The encoded Zba board instances derive both instruction decoders
and both fetches from the RAM word. They cover Bare and Sv39
word-aligned fetches for every register operation and operand
combination. The paged instance retains the page-table prefix
and the post-fetch direct TLB.

### Q123 Reachable mstatus.SD consistency

The source mstatus.SD bit agrees with the dirty FS summary at reset
and remains consistent across supported CSR writes, ordinary
instructions, floating-point writeback, traps, exception returns,
and board bus steps. The invariant discharges the source SD
premise used by the related Sail trap and xRET bodies.

The reachable xRET profile combines SD consistency, the legal
MPP/MPV state, fixed MISA.S and MISA.U, and the aligned exception
PCs. The C.NOP matched-fetch macro now derives the actual generated
RVC decode and active success, and preserves the full board state.
The six FSGNJ.S/D bodies cover all three sign operations for both
widths, accounting for NaN boxing and FS/SD, the direct source
retirement, and the full hart relation through the retirement clock.

The FSGNJ matched-fetch wrapper also pairs the actual generated
decode run with source execution, retirement, and the board clock.
It preserves the full board invariant for the six single- and
double-precision sign operations. Generated stateful decode is
still an explicit certificate at the fetched state.

The MRET/SRET board macro connects the actual fetched instruction
through the generated return body, the saved exception PC and the
clocked board relation. It samples minstret at the incoming privilege
and tests the clock filter at the return privilege. The proof
pairs the real source return and routed RAM schedule, with exact
retirement observation.

### Q124 Encoded exception returns

`ScalarAccessBoardReturnFromSource.v` derives the actual Bare RAM
fetch for either xRET word. `ScalarAccessBoardPagedSret.v` derives
the actual SRET fetch from the direct Sv39 walk and the two RAM
halfwords, preserving the resulting TLB and both exact source steps.

### Q125 Split SRET, encoded C.NOP, and checked interrupt dispatch

`ScalarAccessBoardSplitSret.v` pairs SRET fetched through separate W2
translations and preserves the final direct TLB. `ScalarAccessBoardCNopFromEncoded.v`
derives C.NOP from the RAM halfword at both PC positions. In
`ScalarAccessBoardCoherentHalfFetch.v`, a coherent source hit emits its
translation prefix while Sail reads the same halfword from RAM. Cache
eviction and writes disjoint from cached bytes preserve coherence.
`ScalarAccessBoardInterruptMacro.v` pairs each checked dispatch with
its actual active-step short circuit, clock, and source trap schedule
given the handler and final board certificate. `ScalarAccessFpSignEncoding.v`
checks the six source decodings and the generated privilege, ISA and
FS enable checks.

### Q126 Encoded and selective SFENCE.VMA

`ScalarAccessSfenceAllDecode.v` proves the actual generated x0,x0
encoding through the configured Sv39 enable check. The Bare and Sv39
wrappers derive the instruction fetch and decode from RAM and preserve
the exact source bus trace through the clocked board round.
`ScalarAccessBoardSfenceSelected.v` relates the full board retirement
and selective address/ASID flush for arbitrary instruction registers
from the matching fetch and decoder run. The selected virtual address
must be canonical when present.

### Q127 Full machine timer interrupt

`ScalarAccessBoardFullMti.v` derives the actual clocked interrupt
round for a selected MTI in M-mode with legal direct/vectored MTVEC,
canonical trap status and EPC, and the clock filter premise. The proof
includes the exact trap observation and empty transaction trace, full
hart/device/cache/control state, and the direct source board schedule.
`ScalarAccessBoardLrRead.v` relates the generated reserved-read RAM
request and its actual payload to the source RData transaction and route.

### Q128 Nondelegated interrupt family

`ScalarAccessMachineIrqHandler.v` checks the actual generated handler
for a machine-targeted interrupt. `ScalarAccessMachineIrqHart.v` proves
exact source causes and vector targets and the full hart relation for
all six supported source numbers. `ScalarAccessBoardMachineIrqFrame.v`
and `ScalarAccessBoardMachineIrq.v` connect actual dispatch, handler,
clock, architectural observation, source schedule and board state.
The selected interrupt must target M, even when the interrupted
hart was in S or U.

### Q129 Delegated interrupts, FP arithmetic and memory access stages

`ScalarAccessSupervisorInterruptRun.v` and
`ScalarAccessSupervisorIrqHart.v` check the actual delegated handler,
cause, STVEC target and post-handler hart relation.
`ScalarAccessBoardSupervisorIrq.v` checks the clocked board round
for supported interrupts delegated from S or U to S.
`ScalarAccessBoardPendingInterrupt.v` joins machine and supervisor
targets and proves uniqueness for any matching labeled direct-source
macro and any Sail macro with the same initial input and policy.

`ScalarAccessFpBinaryState.v` and `ScalarAccessBoardFpBinary.v` check
FADD, FSUB, FMUL and FDIV in S and D format, including applicable
rounding and exception-flag accrual, from matching source fetch and
actual Sail fetch/decode certificates. `ScalarAccessBoardResetSfenceAll.v`
starts the encoded Bare SFENCE.VMA x0,x0 round at the related reset state
with its instruction word in RAM.

`ScalarAccessBoardLrPma.v` checks the LR physical policy. The generated
one-fragment virtual read in `ScalarAccessBoardLrVirtual.v` runs the
reservation installation and records its trace from a supplied translated
read. `ScalarAccessBoardMtimecmpFromFetch.v` checks the exact source
mtimecmp[0] MMIO transaction and its scheduled CLINT tick.

### Q130 Waiting, pre-fetch dispatch and Bare LR.D

`ScalarAccessBoardWaiting.v` covers both pending and no-pending
rounds for an already-waiting hart, deriving the actual board's
no-forced-exit signal. It proves the exact source idle or wake outcome
and uniqueness of the labeled source round and the actual generated
round. `ScalarAccessBoardBeforeFetch.v` joins those cases with active
pending-interrupt dispatch and preserves the WFI boundary relation.

`BoardTrapVectorModes.v` shows that both board profiles preserve
the supported MTVEC and STVEC modes from reset across hart steps,
bus schedules and device snoops.

`ScalarAccessBoardLrCheckedRead.v` constructs the generated
checked-memory loop for the aligned W8 LR RAM read from actual
PMA/PMP and physical read runs. `ScalarAccessBoardLrTranslateRead.v`
composes the checked read with the generated Bare translation, for
all four aq/rl encodings.

### Q131 Routed dispatch, coherent split fetch and instruction bodies

`ScalarAccessBoardBeforeFetchRouted.v` lifts the full two-sided active
interrupt and WFI correspondence to the actual board bus relation.
`ScalarAccessBoardReachableInterrupt.v` uses source reset reachability
to supply MISA.S, canonical SD, MPV and trap-vector modes. Current PC
alignment and the clock filter remain premises.

`ScalarAccessBoardCoherentSplitFetch.v` checks the generated 32-bit
fetch at a halfword-aligned PC modulo four equal to two, including a
source hit or RAM fetch for each half, exact source walk traffic, and
the related final TLB and coherent I-cache. `ScalarAccessBoardBitmanip.v`
checks Zbb, Zbs and SLLI.UW through the generated instruction body and
clocked board boundary from matching fetch and decoder certificates.

`ScalarAccessBoardMtimecmpLoad.v` completes the aligned Bare
mtimecmp[0] LOAD from matching instruction fetch, including the
single source MMIO transaction and clocked board relation.
`ScalarAccessBoardLrReservationState.v` checks the actual reservation
installation and architectural frame. `ScalarAccessBoardLrVmemRead.v`
connects generated address setup, virtual reads and destination writes
to the LR.D execution body. It takes the stages as premises.

### Q132 Aligned Bare LR.D and reachable machine trap status

`ScalarAccessBoardBareLrVmemRead.v` connects the checked Bare read to
the public generated virtual read using the actual reservation installation.
It then derives the destination register write and generated LR.D retirement.
`ScalarAccessBoardLrMacro.v` composes a matching fetch, generated decoder
and prepared LR.D execution with the source RAM request, clock and related
reservation at the outgoing board boundary.
`ScalarAccessLrEncoding.v` proves symbolic source LR.D decoding and the
generated width and Zalrsc guard facts. The symbolic generated opcode
chain remains open.

`BoardMstatusGvaPreservation.v` derives a cleared GVA field along
reachable source board executions, including CSR accesses, traps,
floating-point state updates and device reservation snoops. The reachable
interrupt wrapper now derives GVA from this invariant.

### Q133 Interrupt reservation and generated LR setup

`ScalarAccessBoardIrqReservation.v` proves reservation preservation
through both actual active interrupt paths, and obtains the same result
for any run at the same boundary by Sail determinism.
`ScalarAccessLrFixedDecode.v` checks both decoders on the word
0x1005362F for LR.D x12,(x10).
`ScalarAccessLrSetup.v` derives the actual LR access information and
transformed address from the prepared privilege and pointer-mask runs.
It also checks the configured before/after trigger results.
`ScalarAccessLrPmlen.v` derives the actual zero pointer-mask length for
LR from the common disabled-PMM profile.
`ScalarAccessFpSignDecode.v` checks the symbolic generated opcode chain
and actual F/D/FS guard for FSGNJ, FSGNJN and FSGNJX in both formats.
`ScalarAccessBoardScVmemWrite.v` checks the aligned one-fragment
virtual write for store-conditional.

### Q134 Encoded floating-point sign injection and atomic RAM checks

`ScalarAccessBoardFpSignEncoded.v` derives the actual Bare and Sv39
RAM fetch and generated decode for all six sign-injection encodings,
and proves the complete board retirement and clocked relation.
`ScalarAccessFpBinaryDecode.v` checks symbolic source and generated
FADD, FSUB, FMUL and FDIV instructions in S and D format, including
the legal static and dynamic rounding fields. `ScalarAccessBoardFpBinaryEncoded.v`
derives the complete clocked retirement from actual Bare and Sv39
RAM fetch and the stateful generated decoder.

`ScalarAccessBoardLrFixedFromRam.v` derives both fetches and the actual
generated decode of the fixed LR.D word from Bare executable RAM.
`ScalarAccessBoardAtomicGeometry.v` proves that naturally aligned
LR/SC accesses use a single page fragment. `ScalarAccessBoardAtomicRamPolicy.v`
derives the actual checked aligned LR.D RAM read, including the source
PMP check, configured PMA, split and non-MMIO decisions.

`ScalarAccessBoardScWrite.v` checks both reservation paths through
the generated translated write. `ScalarAccessScPma.v` checks aligned
SC permissions and the actual PMP-then-PMA check, and
`ScalarAccessBoardScVmemExec.v` checks the virtual-write wrapper and
SC.D execution tail. The tail writes the success/failure register
value and actually clears the reservation.

### Q135 Atomic retirement preparation and mscratch modify instructions

`ScalarAccessBoardBareLrVmemRead.v` and `ScalarAccessBoardBareLrPrepared.v`
compose the generated LR.D setup and body, using current privilege for
trigger checks and effective privilege for the memory access.
`ScalarAccessBoardLrMacro.v` shares the clocked board wrapper for
read-only reservation instructions with `ScalarAccessBoardScMissMacro.v`.
`ScalarAccessBoardScRamPolicy.v` derives the SC PMP/PMA success run from
the source RAM aperture. `ScalarAccessScSetup.v` derives the generated
effective privilege, default access information, address setup, and
zero pointer-mask length. `ScalarAccessBoardBareScMiss.v` derives the
generated reservation-miss virtual write and retirement with unchanged
memory. `ScalarAccessScFixedDecode.v` and
`ScalarAccessBoardScFixedFromRam.v` check both decoders and both actual
Bare RAM fetches for SC.D x12,x11,(x10).

`ScalarAccessMscratchModify.v` derives CSRRS and CSRRC register execution
for any source and destination, including write suppression for rs1=x0.
`ScalarAccessBoardMscratchModify.v` proves the clocked board round
from matching fetches and the actual generated decoder, and derives
the complete encoded Bare RAM round for rd=x0/x1.

`ScalarAccessBoardLrFixedMacro.v` and `ScalarAccessBoardScFixedMacro.v`
close the two fixed instruction rounds from actual Bare RAM fetch to
both clocked board endpoints. LR.D loads a W8 RAM value and sets the
reservation. A reservation-miss SC.D returns one, leaves RAM unchanged,
and clears the reservation.

### Q136 Symbolic decoding, coherent aligned fetch and reservation state

`ScalarAccessLrSailDecode.v` proves the actual generated LR.D decoder
for all register and ordering fields. `ScalarAccessMscratchDecode.v`
checks all pairs of source and destination indices for the three
register forms of mscratch. The corresponding encoded Bare board
proofs now take arbitrary register indices.

`ScalarAccessBoardCoherentAlignedFetch.v` checks both successful
direct translation modes at an aligned PC. Source low and high
halfwords may use coherent I-cache hits or independent W2 reads,
while Sail fetches a single W4 at the resulting physical address.
The result includes the exact source fetch trace and the related
direct TLB and I-cache state.

`ScalarAccessBoardScSuccessMacro.v` derives the source and Sail board
endpoints for a reservation match with the exact W8 RAM update, given
a matching generated instruction body. `ScalarAccessBoardReturnReservation.v`
uses Sail macro determinism to show that actual MRET and SRET
retain the related reservation under the return profile.

### Q137 Complete fixed SC.D and symbolic cause CSR writes

`ScalarAccessBoardScRamEffects.v` derives the actual Sail memory
address announcement and conditional RAM write effects.
`ScalarAccessBoardScWriteEa.v` checks the single-fragment announcement.
`ScalarAccessBoardScCheckedWrite.v` checks the generated write loop
and its exact W8 RAM update. `ScalarAccessBoardScRamSuccess.v`
derives both runs from the configured aperture, PMP and PMA.
`ScalarAccessBoardBareScMatch.v` composes the actual translated
write for a matching reservation. `ScalarAccessBoardScSuccessFixedMacro.v`
closes the Bare fetched instruction on the matched branch, and
`ScalarAccessBoardScAnyFixedMacro.v` provides one theorem selecting
the two actual source and Sail outcomes from the related reservation.
`ScalarAccessCauseWrite.v` proves symbolic machine-mode mcause and
scause CSRRW execution, including the old-value writeback and
rejected cause encodings that preserve the stored value.

`ScalarAccessBoardLrEncoded.v` derives the actual Bare RAM fetch,
symbolic decode, checked data read and retirement of LR.D for any
source and destination register and any aq/rl combination.

### Q138 Symbolic SC.D and clocked cause writes

`ScalarAccessScEncoding.v` and `ScalarAccessScSailDecode.v` check
source and generated SC.D decoding for all register and ordering
fields. `ScalarAccessBoardScPrepared.v` constructs the actual
generated execution using the reservation and memory profile.
`ScalarAccessBoardScEncoded.v` derives both instruction fetches,
both decoders and the complete board round, including either exact
RAM outcome and a cleared reservation.
`ScalarAccessBoardCauseWrite.v` composes actual mcause and scause
CSRRW execution with matched fetches, actual generated decoding and
the board clock. It relates the outgoing cause CSR, destination
register and complete board state.

`ScalarAccessAtomicEncodingCoverage.v` reconstructs any word satisfying
the LR.D or SC.D opcode fields from its own register and ordering fields,
so the symbolic board results apply to arbitrary matching RAM words.

### Q139 Encoded FSQRT and word-sized atomics

`ScalarAccessFpSqrtState.v` checks both floating-point square-root
instructions through the generated execution body. It relates the
floating destination, accrued flags, and FS/SD. `ScalarAccessBoardFpSqrt.v`
composes the board step and exposes the common accrual wrapper.
`ScalarAccessFpSqrtEncoding.v`, `ScalarAccessFpSqrtDecode.v` and
`ScalarAccessBoardFpSqrtEncoded.v` check the symbolic encoding,
actual stateful decoding and complete Bare and Sv39 RAM rounds.

`ScalarAccessLrWordEncoding.v`, `ScalarAccessLrWordSailDecode.v`,
`ScalarAccessBoardLrCheckedReadW4.v`,
`ScalarAccessBoardBareLrWordPrepared.v` and
`ScalarAccessBoardLrWordEncoded.v` derive the full LR.W Bare RAM
round with arbitrary register and ordering fields. SC.W's actual
decoder and prepared reservation-miss execution are checked in
`ScalarAccessScWordSailDecode.v` and
`ScalarAccessBoardScWordMissPrepared.v`. The raw-encoding
coverage lemmas now cover LR.W and SC.W as well as LR.D and SC.D.

### Q140 Encoded floating comparisons, SC.W and coherent compressed fetch

`ScalarAccessFpCompareState.v` and `ScalarAccessBoardFpCompare.v`
check the actual FEQ, FLT and FLE integer result, accrued flags,
FS/SD and clocked retirement. The encoding, generated decoding and
encoded-fetch modules extend this to actual Bare and Sv39 RAM.
`ScalarAccessBoardScWriteW4.v` checks the generated W4 announcement
and RAM write. `ScalarAccessBoardScWordPrepared.v` proves that its
Sail word payload writes exactly the source low four bytes.
`ScalarAccessBoardScWordEncoded.v` completes both reservation outcome
branches from arbitrary SC.W register and ordering fields.
`ScalarAccessBoardCoherentRvcChoice.v` composes the actual generated
compressed fetch with source coherent hits or RAM reads at both
aligned and halfword-offset PCs.

### Q141 Encoded FMA and atomic S-stage permissions

`ScalarAccessFpFmaState.v` and `ScalarAccessBoardFpFma.v` prove the
actual fused execution, flags and clocked retirement. The FMA
encoding and decoder modules check the four R4 opcodes and both
formats. `ScalarAccessBoardFpFmaEncoded.v` checks the whole round
from actual Bare or Sv39 RAM.
`ScalarAccessBoardCoherentRvcAnyEven.v` discharges the PC remainder
split from halfword alignment and delegates to the checked coherent
fetch with width-appropriate RAM and PMP premises.
`Sv39EquivAtomicPermission.v` relates actual S-stage PTE permissions
for LR and SC to source load/store permissions, including the A/D
conditions. Atomic cached translation and walk composition are
separate remaining obligations.

### Q142 Encoded FCLASS and prepared paged LR.D

The FCLASS modules relate the generated classifier, zero flag accrual,
and integer writeback. Their encoding and decoder lemmas produce the
actual stateful ext_decode runs for both RV64 formats. The encoded
board wrappers connect Bare or paged RAM fetch to the clocked boundary.

`ScalarAccessBoardPagedLrPrepared.v` composes the active paging branch,
aligned generated virtual read, successful supplied translation and
checked RAM read, physical reservation installation, and destination
write. The shared clocked atomic wrapper gives instruction bodies the
post-fetch direct TLB relation.

`Sv39EquivAtomicTlbHit.v` proves that the generated S-stage hit checks
the cached PTE with the atomic load/store permissions and the A/D
condition. It returns the cached PPN and memory type with unchanged
registers and RAM and no page-table read events.

### Q143 Generated cached translation, FMV bodies, and conversion encodings

`Sv39EquivAtomicTranslateHit.v` and
`ScalarAccessAtomicDirectTranslationCache.v` connect the generated
S-stage TLB hit to the full `translateAddr` run on the board, preserving
the exact related direct cache and producing the source physical address
without a PTE transaction.

The FP move state and board modules prove FMV.X.W/D and FMV.W/D.X
retirement with the actual FP or integer write, including W
sign-extension or NaN boxing as appropriate. The source encodings
for these moves and for F2I are checked symbolically.
`ScalarAccessFpMinMaxOrder.v` proves that the two quiet comparisons with
swapped operands are complementary for unequal bit patterns outside the
two-zero case.

`ScalarAccessBoardPagedLrEncoded.v` combines the verified symbolic LR.D
decoder, the actual aligned Sv39 RAM fetch, the generated cached data
translation, and actual checked physical RAM read in one clocked round.
The source and Sail endpoints agree on the physical reservation and
integer destination. The source virtual alignment also establishes
physical alignment through the selected cached leaf.

### Q144 Paged atomic walks and AMO execution

`Sv39EquivAtomicWalk.v` and `Sv39EquivAtomicTranslateMiss.v` check
actual LR and SC walks, including global-bit inheritance, the Svade
A/D check and generated TLB fill. The source translation and direct-cache
wrappers derive the matching Sail run from either successful direct source
translation constructor and the source RAM transaction evidence.

`ScalarAccessBoardPagedLrFromSource.v` composes actual Sv39
instruction fetch and symbolic LR.D decode with either successful
data-translation path, checked RAM read, integer writeback, reservation
and clocked boundary. Both SC.D outcomes have an actual prepared paged
virtual-write theorem. Their board macro composition still needs checking.

`ScalarAccessAmoExecute.v` composes actual generated AMO.W/D execution
for all nine standard operations from the successful memory and
register runs. `ScalarAccessBoardAmoRamRead.v` instantiates the AMO.D
announcement and old-value read for board RAM given the generated
physical policy runs. `Sv39EquivAmoPermission.v` checks the generated
S-stage PTE permission for ordinary AMO data with the required A/D bits.
`ScalarAccessFpMoveDecode.v` verifies the generated symbolic decoders
for all four RV64 FMV forms.

The RAM commit proof checks the actual generated AMO.D write and its exact
byte update. `ScalarAccessBoardAmoSourceRoute.v` lifts successful RAM
transactions, including BusAMO, through the real one-hart source bus
router and relates the architectural hart commit after snooping.
`ScalarAccessAmoEncoding.v` verifies source decoding for both AMO widths
and all nine operations. `ScalarAccessBoardPagedScEncodedFetch.v` checks
symbolic SC.D decoding together with actual aligned paged fetch.

`ScalarAccessFpCvtF2I.v` checks generated S/D conversion bodies,
integer/flag writeback and source retirement under the matching
rounding-selection premises. `ScalarAccessFpMinMaxEval.v` reduces
FMIN/FMAX evaluator agreement to the strict comparison kernel on distinct
ordered inputs outside the signed-zero case. NaN, zero, flag and
equal-input selection are proved directly.

### Q145 Encoded FMV, generated AMO decode and matched retirement

The FMV encoded board modules run all four source and generated
encodings through actual Bare and Sv39 RAM fetch and retirement.
The W directions verify sign extension or NaN boxing and the D
directions preserve all operand bits.

`ScalarAccessAmoSailDecode.v` proves generated decoding for both
widths, nine standard operations, symbolic registers and aq/rl.
`ScalarAccessBoardAmoRamExecute.v` composes actual generated AMO.D
announcement, read, commit and result with the supplied generated
setup and protection runs. `ScalarAccessBoardAmoMacro.v` connects
matched fetch and generated execution to the exact source BusAMO
event, RAM update, reservation frame and clocked board endpoint.

The generated `fle` comparison agrees with the bit-level ordering
outside the two-zero case. The FMIN/FMAX instruction body and clocked
board wrappers consume a strict-comparison witness for distinct
ordered operands, together with a matching fetch and decoder run.
F2I has guard-to-decode adapters with the generated candidate-shape
equalities as premises.

### Q146 Encoded min/max and actual atomic RAM

`ScalarAccessBoardFpMinMaxEncoded.v` proves the four FMIN/FMAX
encodings through actual Bare and Sv39 RAM fetch and generated decode,
under the ordered-input comparison witness. The source and Sail
results and accrued flags agree in the clocked boundary.

The paged SC.D match/miss macro modules derive execution from the
generated cached Sv39 data translation, physical RAM policy, and
related reservation. The clocked results distinguish the exact
eight-byte update on a match from unchanged RAM on a miss.

The AMO.D Bare setup, RAM-policy and execution modules discharge the
generated setup and protection premises from the board profile.
The W4 RAM modules verify the actual AMO.W announcement, old-value
read, four-byte commit and sign-extended destination writeback.

### Q147 Encoded Bare AMO and post-translation SC execution

`ScalarAccessBoardBareAmoEncoded.v` covers both AMO widths with
actual source and Sail decoding, the aligned generated physical
operation, exact RAM update, and clocked retirement. AMO.W writes
the sign-extended old four-byte value. AMO.D writes the old
doubleword. The final source and Sail reservations are related.

The SC after-translation modules establish the real generated
match/miss virtual-write and cancellation sequence when address
translation updates the Sail TLB before checking the reservation.
`ScalarAccessFpCvtF2IDecodePrefix.v` derives the actual FCVT.W.S
generated candidate, including its rounding field and dynamic
single-precision FPU guard.

### Q148 Encoded Sv39 AMO.D and AMO alignment faults

The atomic permission, walk and translateAddr modules now cover
ordinary AMO data as well as LR/SC. A matched source direct
translation determines the actual Sail read sequence, selected
physical address and post-translation cache.

`ScalarAccessBoardPagedAmoEncoded.v` connects actual aligned Sv39
RAM fetch and symbolic decode, data TLB hit or page walk, generated
AMO.D read-modify-write, and clocked retirement. The exact source
event is a BusAMO after any data PTE reads, and the endpoints agree
on RAM, old-value writeback and reservation.

`ScalarAccessAmoMisaligned.v` checks the generated early
store-access fault before translation and the labeled source fault
with only the fetch trace. It supplies the execution and source
pieces of a future full clocked trap. `ScalarAccessFpCvtF2IState.v`
derives generated rounding selection from the source rounded mode
and compares the resulting flags and x-register writeback.

### Q149 Encoded Sv39 AMO.W and raw AMO decoder coverage

`ScalarAccessBoardPagedAmoWordExecute.v` derives the actual four-byte
read, read-modify-write announcement and commit after the generated
data translation. `ScalarAccessBoardPagedAmoEncoded.v` uses that body to
pair the two widths with actual aligned Sv39 fetch and either successful
data-translation path. AMO.W writes the sign-extended old four-byte
value, and AMO.D writes the old doubleword. Both compare exact RAM and
reservation state through the clocked boundary.

`ScalarAccessAtomicEncodingCoverage.v` reconstructs each decoded AMO
word from its fields. At opcode 0x2F a successful source AMO decode
therefore determines the actual generated Sail decoder result.

### Q150 Cached Sv39 SC.D and conversions with an FP destination

`ScalarAccessBoardPagedScEncodedMacros.v` pairs actual aligned Sv39
RAM fetch and symbolic SC.D decode with the successful cached data
translation. Its two board theorems retire with the matching result
and reservation clearance. The matching-reservation case commits
the RAM store, and the reservation-miss case leaves RAM unchanged.

`ScalarAccessFpCvtToFState.v` uses the resolved source rounding mode
to derive the generated rounding selection, the floating result,
accrued flags and full related poststate. It covers the four integer
source formats in S and D and both directions of precision conversion.
`ScalarAccessBoardFpCvtToF.v` lifts these results to paired clocked
retirement with matching actual fetch and decode. The shared FP
destination proof accepts the corresponding source evaluator.

`ScalarAccessFpCvtToFEncoding.v` relates the exact register, format
and rounding fields of these conversion words to the source decoder.
`ScalarAccessBoardMisaProfile.v` transports the configured source
MISA invariant from a reachable system into the related Sail state,
derives its nine enabled extension bits, and preserves the MISA
lookup across interrupt update and retirement sampling.

`ScalarAccessBoardClockProfile.v` shows that altering only the machine
cycle-inhibit filter in the Sail register state leaves the old board
relation intact. A generated tick from that state can keep the cycle
counter fixed while the related source clock increments it. The clean
filter profile holds at the configured reset, is preserved by the
existing control frame, and derives both counter gates for every
privilege. The generated decoder also rejects the two filter CSR
addresses in this configuration.

### Q151 Clock and MISA schedule, and clocked AMO access faults

`ScalarAccessBoardClockSchedule.v` carries only the two counter
filter registers across each execution link. It gives the
related endpoint and an actual generated schedule, with zero
filters at each boundary, and also replays covered Sail schedules
back to source. `ScalarAccessBoardClockMisaProfile.v` adds the
configured MISA facts. The canonical source schedule preserves MISA,
so the coupled relation supplies all nine generated extension-bit
guards at sampled boundaries.

`ScalarAccessBoardAmoMisaligned.v` combines the early generated
AMO.W/D access fault with the selected machine or supervisor trap
handler, source outcome, exact fetch-only source transaction trace
and the scheduled clock. It takes the matching actual fetch and
decoder run as a premise.

`ScalarAccessFpCvtF2I64Decode.v` checks the generated rounding-mode
and register decoding prelude followed by its XLEN or valid-double-
register guard. It proves the candidate actually returns the decoded
instruction when the corresponding FPU guard succeeds.

### Q152 Encoded FCVT.W.S and Sv39 AMO access faults

`ScalarAccessBoardFpCvtF2IGeneric.v` derives the actual F2I body
from rounding resolution and the matched instruction. The FCVT.W.S
instances in `ScalarAccessBoardFpCvtF2IEncoded.v` obtain fetch and
FPU-guarded decode from the actual aligned Bare or Sv39 RAM word,
retire through the scheduled clock, and preserve the related
integer result and accrued flags.

`ScalarAccessFpPrecisionDecode.v` proves that both symbolic
precision conversion encodings select their actual generated
decoder candidate, which reads its rounding and register fields
before the double-precision guard.

`ScalarAccessBoardPagedAmoMisalignedEncoded.v` supplies actual
Sv39 RAM fetch and symbolic decode to the misaligned AMO.W/D trap.
Any instruction-fetch PTE reads remain in the trace, and the early
alignment fault issues no data transaction.

### Q153 Encoded precision conversion and Sv39 LR.W

`ScalarAccessBoardFpPrecisionEncoded.v` pairs actual aligned
Bare and Sv39 fetch and guarded generated decode with both precision
conversion bodies. The matched clocked endpoints include the accrued
flags, floating result and FS state. The proof uses the actual
double-precision guard for both directions.

`ScalarAccessBoardPagedLrWordBody.v` composes the generated body from a
checked physical four-byte read and sets the reservation after data translation.
`ScalarAccessBoardPagedLrWordRetire.v` derives the checked read and combines it with actual
encoded Sv39 fetch, an exact TLB hit or PTE-read/fill trace and clocked
retirement. The integer result sign-extends the four-byte value and
both states record the same reservation address.

### Q154 Before-fetch control flow with the reachable profile

`ScalarAccessBoardBeforeFetchClockMisa.v` covers the waiting and pending
interrupt outcomes before ordinary fetch. It derives MISA-S and both
counter gates from the reachable profile. The exact source route and
generated endpoint preserve the zero filters, configured MISA and WFI
saved-state relation. Existing source invariants discharge the trap CSR
requirements from reset, with PC legalization stated separately.

`ScalarAccessAtomicVirtualTranslationFault.v` pairs generated
translate-and-read and translate-and-write fault runs with explicit
virtual-access results. The aligned LR wrapper returns a translation
fault before reservation installation or a memory value read.

`ScalarAccessFpCvtI2FDecode.v` checks the generated integer-to-FP
candidate bodies in both precisions, including their rounding and
register prelude and the distinct XLEN and valid-double-register
guards. The complete generated decoder prefix coverage for these
candidates remains a separate proof obligation.

### Q155 Matched RAM fetch and atomic alignment

`ScalarAccessBoardMatchedRamFetch.v` combines the actual source and
Sail fetch paths at PC modulo 4 equal to 0 or 2, starting with an
empty source I-cache. The successful RAM route records the exact
trace, preserves the register frame and carries the fetch TLB
relation. The split path obtains the upper half only after decoding
the lower half as the start of a 32-bit instruction.

`ScalarAccessBoardFetchAperture.v` proves agreement of the RAM extent
check for an aligned word when board RAM size is a multiple of four.
An explicit six-byte RAM instance distinguishes a source compressed
fetch from the Sail word-fetch bus fault. The fixed RVA20 RAM size is
aligned and satisfies the extent lemma.

`ScalarAccessBoardTraceRegisterFrame.v` derives preservation of a
register from absence of a write to it in the actual event trace.
`ScalarAccessLrScMisaligned.v` checks the generated early access fault
for LR.W/D and SC.W/D and the corresponding source outcome with a
fetch-only bus trace. Composing from the generic board profile and
through the clocked trap handler is still open.

### Q156 FMIN/FMAX without a comparator assumption

`src/ISA/FloatOps.v` compares non-NaN operands by sign, exponent and
significand for minNum/maxNum, following the concrete ordered
comparison in generated `fle_S`/`fle_D`. The abstract quiet
less-than operations have no ordering law in `FloatOps`. The previous
source evaluation therefore required a separate comparator premise in
the actual round proofs.

The pure selection keeps the existing NaN and signaling-NaN flag
branches and the ordered handling for a pair of signed zeros. Both
`Hart.v` and `src/Exec/Runner.v` already share `eval_fp_arith_instr`, so
the Runner uses the repaired evaluation through that same entry point.
The checked FMIN.S, FMAX.S, FMIN.D and FMAX.D encodings run actual
aligned Bare and Sv39 fetch, decode, floating writeback and clocked
retirement with the accrued flags and related state.

### Q157 Reservation and labeled board boundaries

`ScalarAccessBoardReservationProfile.v` adds the exact source/Sail
reservation relation at fixed-board reset. It gives a witness that the
previous clock/MISA boundary alone admits incompatible reservations.
The WFI idle, WFI wake and before-fetch machine/supervisor interrupt
proofs preserve the relation.

The successful RAM fetch construction now selects a common source
observation from a coherent cache before choosing the related sampled
Sail state. The original empty-cache interface follows from this
result. Fetch faults and integer writebacks expose control and
reservation frames for clocked composition.

`ScalarAccessAtomicExecuteFault.v` and
`ScalarAccessAtomicNoncanonicalFault.v` cover generated LR, SC and AMO
execution on early address or translation faults and the corresponding
Sv39 noncanonical source/direct translation and source instruction fault.
`ScalarAccessSourceFetchReadPrefix.v` proves that source translation
walk transactions only read memory, including when a fetch trace is
split. `ScalarAccessBoardLabeledMacro.v` lifts RAM macro observations to
the labeled board relation with the exact source drain trace and Sail
outcome.

`ScalarAccessBoardSourceFetchTotal.v` covers both source fetch widths:
the source PMA permits fetch precisely within the fixed RAM aperture.
For any source instruction fetch, the construction obtains an outcome
and a routed RAM trace that leaves RAM unchanged.
`ScalarAccessBoardClockedIntWrite.v` builds a clocked and
reservation-preserving board round from a matched integer writeback.

`BoardCurrentPcAlignment.v` proves that every board hart reachable from
an even reset PC keeps its current PC and saved EPCs even. The proof
covers direct and relaxed source stepping, including compressed and
base control flow and WFI. In particular it establishes
`legalize_epc (hart_pc h) = hart_pc h` without a separate PC assumption
at the reachable boundary.

### Q158 Clocked fetch faults and register decodes

`ScalarAccessBoardFetchFaultClocked.v` composes a matching faulting
fetch with trap entry and the board clock, preserving the reachable
clock profile and reservation. The fixed-board adapter derives the
trap CSR and legal-PC premises from source reachability.

`ScalarAccessBaseRegisterDecodeComplete.v` proves that every successful
source base integer-register decode under OP and OP-32 reconstructs the
raw word in its canonical constructor encoding. The branch and
misaligned-AMO board lemmas expose the unchanged control and reservation
registers or the reusable early-address-fault construction.

### Q159 Active integer instructions

`ScalarAccessBoardFetchReplay.v` specifies the matched fetch interface
used by instruction dispatch, including raw bits or an exact exception
context, the source RAM trace and the Sail TLB and register frames.
`ScalarAccessBoardBaseAluClocked.v` derives clocked retirement and the
reservation and waiting outcomes for decoded base ALU instructions.
`ScalarAccessBranchRawDecode.v` reconstructs a successful base branch
from its raw fields for each of the six branch conditions.

The matched fetch dispatcher retires base ALU and RV64M instructions
under the reachable board clock and exact reservation profile. The
RV64M raw encoding theorem covers the multiply/divide selector on OP
and the legal RV64M selectors on OP-32. The high-half fetch protection
theorem preserves the successful low-half read and both direct
translation traces on a high-half access denial.

The base OP-IMM and OP-IMM-32 decodes reconstruct their canonical
instructions from raw bits. The immediate and register ALU dispatchers
use these source decode classes to execute the generated instructions
after any matched fetch. The compressed writeback dispatcher combines
the generated compressed expansion and the exact clocked writeback.

`ScalarAccessBoardReservationReplay.v` carries exact reservations and
waiting states through any covered Sail schedule from reset, with
optional silent source I-cache eviction before active instruction
dispatch. The replay theorem is conditional on active instruction
coverage and refines the source schedule to the relaxed board.

`ScalarAccessIllegalDispatch.v` covers the generated base and
compressed illegal instruction execution branches after a decoder
returns the matching illegal constructor. The non-retiring postlude
exposes the exact Sail trap outcome for board composition.

### Q160 Protection, page-walk and device routes

`ScalarAccessBoardLowFetchProtection.v` covers the low fetch protection
fault at either even PC residue. The proof checks the aligned Sail W4
policy against the source W2 policy and retains the exact translation
trace, TLB and registers. `ScalarAccessSourceTranslationDeterminism.v`
proves a unique direct translation result and Sv39 walk trace when
both candidate traces run on the same initial RAM.

`ScalarAccessBoardMtimecmpRoute.v` checks the aligned W8 write to
mtimecmp[0] in the actual Sail MMIO effect handler and the matching
source board route, including the updated device value and IRQ state.
The generated checked-store wrapper remains separate. The two
`ScalarAccessBoardPagedScWalk*Body.v` proofs compose an actual direct
Sv39 source walk with generated SC.D execution for both reservation
match and miss.

`ScalarAccessBoardFetchTotal.v` constructs a common source and Sail
fetch at any even PC under the board fetch profile, with a coherent
source I-cache. The callback fixes the RAM observation and final TLB
before the sampled Sail registers. It covers compressed and base
successes plus translation and protection faults on either half.

The conditional-branch dispatcher links all six raw encodings to
clocked board execution. The LR.W/D and SC.W/D misalignment proofs
derive actual generated execution from the board profile and deliver
clocked access traps with exact fetch-only source traffic.

`ScalarAccessSourceCoherentFetch.v` builds a matching successful
source fetch from a coherent cache and a direct translation, and
preserves the source cache coherence invariant.

### Q161 Reachable fetch and remaining instruction coverage

`ScalarAccessBoardReachableFetch.v` derives the common fetch from
fixed-board reset reachability and the related board profile. WFI,
interrupts and fetch faults are discharged by
`ScalarAccessBoardDispatchCoverage.v`, which reduces the active
schedule proof to successfully fetched base and compressed instructions.

`ScalarAccessBoardDispatchInteger.v` discharges base immediate and
register ALU instructions, RV64M and conditional branches from this
coverage premise. The remaining successful instruction cases and
whole-board reverse execution still require coverage.

`ScalarAccessBoardDispatchSchedule.v` specializes the checked
reservation-aware replay theorem to the fixed board, leaving successful
instruction coverage as its premise. `ScalarAccessFpDisabledGuard.v`
derives the actual generated FP enable check from a disabled source FS
state in both MISA-F branches, with the corresponding register reads.

### Q162 Jump and synchronous trap composition

`ScalarAccessBoardDispatchJump.v` checks clocked JAL and JALR
retirement from the common fetch interface. It uses the related link
write and exact target, and preserves the reservation and waiting
relations. The synchronous exception handler now includes the
generated illegal-instruction context with the original instruction
bits as the trap value.

Raw JAL/JALR and LUI now discharge their base opcode cases from the
matched-fetch coverage premise. A source Sv39 page walk followed by a
failed SC.D reservation now has a complete labeled and clocked board
round from the matched fetch, with no store on failure.

### Q163 Coherent fetch reflection and SC writeback

`ScalarAccessSourceFetchObservationDeterminism.v` proves that two routed
source fetches from the same coherent I-cache and RAM have the same
decoded outcome or exact fault and the same final direct TLB.
`ScalarAccessBoardCoherentFetchReflection.v` reflects an actual such
source fetch to the generated Sail fetch, preserving RAM and the
register frame. The forward and reverse results are for fetch, with
successful instruction execution handled by the dispatch coverage
proofs.

`ScalarAccessBoardIllegalDecode.v` composes paired fetch, generated
illegal execution, source trap, and the final board clock. The
`ScalarAccessBoardPagedScWalkMatchMacro.v` and
`ScalarAccessBoardPagedScWalkMissMacro.v` results give full SC.D
matched-fetch rounds after a direct Sv39 walk. The matching
reservation commits the RAM write. The failed reservation performs
no store.

The compressed ALU coverage packages the checked writeback field
classes, including C.ADDI, and dispatches those cases through the
common clocked RVC proof. `RvcEquiv_ControlDecode.v` covers the source
C.J, C.BEQZ and C.BNEZ field decoding and the corresponding generated
execute redirects.

`ScalarAccessReservationMismatchCounterexample.v` confirms why active
reservation equality is required. The source SC.W takes its success
rule while a Sail state related only by `R_hart` can execute the
generated reservation miss after its reservation register is cleared.

`ScalarAccessBoardDispatchUpper.v` covers LUI and AUIPC from the
raw opcode and matched fetch. The integer writeback callback now
receives the complete related prepared hart, so AUIPC takes its PC
from the same relation as the source. Existing ALU, RVC and multiply
and divide callers use its register projection.

### Q164 Aligned load classification and relaxed safety

`ScalarAccessBoardSourceAlignedLoadTotal.v` constructs the source
aligned-load translation and its exact RAM walk. It classifies the
result as a translation fault, a protection denial, a successful
RAM read, or permitted I/O. The matched-fetch adapter gives the exact
source retirement or trap for the checked data result.

The common dispatch also handles the canonical C.NOP and the illegal
trap when the paired decoders return the corresponding illegal
instruction. `ScalarAccessBoardRelaxedSafety.v` transfers any
boundary-state safety invariant from the relaxed board to the
reference schedule under the successful-instruction coverage premise.

`ScalarAccessBoardAlignedLoadReplay.v` composes paired fetch and an
aligned source RAM load witness with the generated Sail data
translation, read, writeback and board clock. It preserves the waiting
and reservation relations. The theorem exposes the paging, PMP and
pointer-mask guards. `ScalarAccessBoardDispatchRvcResidual.v` removes
the certified compressed ALU and canonical C.NOP cases from the
compressed dispatch premise.

`ScalarAccessBoardSourceAlignedStoreTotal.v` gives the analogous
source aligned STORE classification. Its RAM success includes the
exact write buffer and ordered RAM drains, with their final
byte-level memory effect.

The seven base LOAD encodings and four base STORE encodings reconstruct
from a successful source decode and its raw fields.
`ScalarAccessBoardMtimecmpWrite.v` now links generated checked
effective-address and value phases for the concrete mtimecmp[0] W8
device write, along with the source board route and effect trace.

`ScalarAccessBoardDispatchRamLoad.v` connects the raw LOAD encoding
proof to that actual clocked RAM branch. It derives the canonical
instruction fields and LD signedness from the source decoder.

`ScalarAccessBoardAlignedStoreReplay.v` composes paired fetch and an
aligned source RAM store witness with actual generated Sail data
translation and write. The Sail wide write yields the same RAM as
the source byte enqueue and ordered drains. The clocked macro
preserves the waiting and reservation relations and accounts for the
source bus transactions.

### Q165. Base dispatch for memory success, fences and WFI entry

The raw STORE dispatcher reconstructs all four base STORE widths and
invokes the checked aligned RAM replay. The combined base dispatch
now excludes the integer cases, FENCE.I, FENCE RW/RW, FENCE.TSO, M/S
WFI entry, and the paired aligned RAM LOAD and STORE cases.
The fence and WFI endpoints retain the clock, reservation, and
waiting relations. The permitted MRET/SRET replay also exposes these
endpoint frames for composition.

Aligned RAM dispatch obtains the paging, SATP, MSTATUS and PMP
profiles from source reset reachability. Reachable source MENVCFG
and SENVCFG keep their pointer masking fields clear and the hart
relation transfers these fields to Sail. Machine-effective data
access still carries the Sail MSECCFG pointer masking guard.
A successful direct translation and RAM/PMP witness remains part of
the aligned RAM case.

Raw LR.W, LR.D, SC.W and SC.D now decode to the matching generated
Sail instructions from any successful source decode with the atomic
opcode. For reachable misaligned addresses the raw cases reduce to
the existing checked fetch-only access-fault macros, including the
selected trap route, clock, and reservation relation.

For an aligned LOAD with a failing direct translation, the paired
fetch and RAM-executed walk now lead to the actual generated LOAD
trap and M/S exception postlude. The theorem preserves the exact
source fetch-plus-walk trace and unchanged RAM, and relates the final
hart states. The SFENCE.VMA all-address/all-ASID replay now exposes
the clock and reservation frames for its board endpoint.

### Q166. Privileged returns and ordinary trap endpoints

Permitted MRET and SRET now consume the common matched-fetch
callback. Source reachability supplies the legal MSTATUS mode,
synchronized SD bit and EPC alignment. The result is a common
clocked board round with the exact reservation and WFI relations.
Permitted SFENCE.VMA x0,x0 similarly runs the actual decoder and
S-stage flush at a matched fetch. The ordinary trap finalizer
packages an actual active trap and its supplied body frames with
the generated handler, clock, and full board relations.

The base residual theorem uses the permitted MRET, SRET and
SFENCE.VMA x0,x0 dispatchers and the misaligned raw LR/SC dispatcher.
The focused SIG write route now matches the two checked W4 stores
with the generated Sail device behavior and projected source bus
transactions. The FP result replay retains the control, waiting and
reservation frames, including for FMIN/FMAX.

### Q167. Complete LOAD translation-fault and FMIN/FMAX endpoints

The aligned LOAD translation-fault round now consumes the common
ordinary-trap finalizer and preserves the related board state,
filled TLB, WFI state and reservation. The raw LOAD dispatcher
derives the page/access fault choice and all trap legality guards
from a classified source walk and reset reachability. A failing
source translation has non-machine effective privilege, so source
reachability also supplies the PMM condition.

All four enabled FMIN/FMAX forms now dispatch from their raw opcode,
format and operation fields through the generated decoder/body and a
clocked board round using SailFloatOps. The machine PMM field is
checked clear at reset and across Sail traces that frame MSECCFG.

The base residual dispatch now also discharges the complete aligned
LOAD translation-fault branch and the enabled FMIN/FMAX fields.
Register CSRRW, CSRRS and CSRRC on mscratch have a checked raw
dispatcher in M mode, including the no-write case for x0 on
CSRRS/CSRRC.

### Q168. Covered-program replay and the broad PMA aperture

The covered-program schedule theorem takes concrete base and
compressed instruction predicates on paired reachable fetches. From
these it derives the verified relaxed source schedule for an actual
Sail schedule. It uses SailFloatOps and covers the verified
instruction and data-route classes in those predicates. The base
software breakpoint now also has a separately checked matched-fetch
board round. Naturally aligned LOAD denied by PMP after a positive
PMA check returns the generated access fault before reading data.

The original broad JSON MMIO PMA entry permits a W4 data load at
0x10000000 although the scalar board has no routable device there.
For related prepared hart states the source scalar load raises an
access fault and the actual generated LOAD body exits through the
physical memory failure. The original profile and this witness are
retained. The runtime PMA table with the exact source-board ranges
is under separate verification. Installing it keeps the generated
instruction definitions and avoids a sub-page SIG entry in the JSON
configuration.

The aligned RAM LOAD PMP denial now has a full matched-fetch board
round for either Bare or Sv39 data translation. It preserves any
source walk TLB fill, and the final machine/supervisor trap, clock,
WFI and reservation states agree. The reachable raw decoder
adapter derives the source paging and trap guards.

### Q169. Exact runtime PMA table

The alternative runtime table matches the source scalar board for
scalar data, instruction fetch and PTE region permissions. Its
installation preserves the architectural hart registers, and the
generated PMA check returns the source access fault at the unrouted
UART address. The related reset hart and PTE table are checked.
Coverage for restricted programs now includes EBREAK and aligned
RAM LOAD PMP denials.

Under the exact table, the generated physical LOAD or STORE address
check returns the source PMA access fault before reading or writing
data. The proof includes the generated PMP priority check and its
register trace.


### Q170. Reachable STORE faults and ECALL

Covered-program replay now consumes raw aligned STORE translation
faults and RAM PMP denials. The generated faults preserve the
translation effects before the handler, and the clocked boundary
relates the final hart, cache, devices, WFI state and reservation.
ECALL dispatch derives the cause from the executing privilege and
uses the configured machine or supervisor trap route.

### Q171. Direct compressed control flow

C.J, C.BEQZ and C.BNEZ now dispatch from the paired compressed fetch
and quadrant/funct3 fields to a clocked covered-program round. The
proof checks the generated decoder and ExecuteAs redirect and uses
the two-byte fall-through PC for untaken branches.


### Q172. Aligned scalar data classification and the UART aperture

Source direct-translation totality classifies raw aligned LOAD and
STORE for covered replay. A translation fault or a successful
translation into RAM yields a covered encoding. A remaining route
records the physical address, resulting TLB, walk trace, and the
PMP/PMA denial or allowed I/O classification. The machine pointer
masking guard remains explicit.

Installing the exact PMA table in the prepared related aperture state
makes the actual Sail LW and SW at 0x10000000 return the corresponding
access fault, with unchanged hart and physical memory. The original
broad-table LW failure remains checked. This fixture checks the
instruction body. The scheduled round still uses the original
board PMA profile.


### Q173. Exact scalar PMA across the physical address space

Every exact PMA region ends at or below 4 GiB. Generated region
selection therefore rejects addresses outside the source's physical
address width even when the 64-bit access range would wrap.
The exact scalar LOAD and STORE PMA checks now agree for every
64-bit address for widths 1 through 8. The physical fault theorems
derive the checked generated read and write announcement faults
with PMP priority and unchanged memory. The previous statements
remain as specializations.


### Q174. Compressed indirect jumps

For both C.JR and C.JALR, the generated decoder runs for every
nonzero source register in the configured MISA. The checked
concrete decoder runs use only the MISA read, so their traces
replay on arbitrary related harts with that MISA. The raw board
rounds use the masked register target. C.JALR uses PC + 2 for
the link write. The compressed coverage predicate includes both
encodings.


### Q175. Raw Zba register dispatch

The raw OP and OP-32 decoder reconstructs SH1ADD, SH2ADD, SH3ADD,
ADD.UW, SH1ADD.UW, SH2ADD.UW and SH3ADD.UW with arbitrary register
fields. The board dispatcher checks the corresponding generated
decode and writeback through the common clocked retirement proof.


### Q176. Compressed breakpoint

C.EBREAK decodes from its paired compressed fetch and redirects
through generated EBREAK. The checked round routes the breakpoint
from M, S or U under the reachable board guards and retains the
exact fetch traffic, waiting state and reservation relation.
The covered-program replay includes the compressed encoding.

### Q177. Raw CLINT timer loads

The covered base predicate now includes aligned W8 LOAD at mtime
and mtimecmp[0] under the explicit hart-zero, effective machine
privilege, PMM and PMP guards. Both dispatchers derive the matching
sampled fetch and RAM prefix through one shared proof, then use
the actual generated and source CLINT access. Their clocked rounds
preserve the device and architectural state relations, including
WFI and reservation, and the original timer macro API is retained.


### Q178. Exact PMA denial after virtual translation

The exact-table LOAD and STORE physical faults now compose with
the generated aligned virtual operations. After paired successful
Bare or Sv39 translation, the virtual trap reports the original
VA and preserves memory. The related source fault carries the
translation's final TLB and keeps the STORE buffer unchanged.
The paired translation and paging runs are explicit premises.


### Q179. Exact PMA reset and propagation

Installing the exact table at reset preserves the direct TLB
relation, CLINT and signals, software MIP, WFI, reservation and
clock filters alongside the checked architectural relation. Both
sides identify hart zero. A generated macro whose trace frames the
PMA register carries the installed table to the next boundary.


### Q180. Exact instruction fetch PMA fault

Source fetch PMA denial is equivalent to generated exact-table
denial throughout the 64-bit address space. The generated PMA
check composes with the real PMP-priority scan and physical read.
Given a successful generated translation, fetch_bytes returns the
instruction access fault at the requested virtual address and
preserves memory.

The current covered-program schedule still uses the original
scalar_board_sv39_controls PMA field. The checked exact-table
reset, fetch and data-access lemmas supply the PMA parts of a
generalized boundary and schedule proof.

The continuation passed the serial incremental Rocq 9.1.1 project
build with 903 registered proof sources. The original 3.5 GB virtual
memory limit exhausted on two dispatch checks in the writable
workspace copy. The coordinator retried with a 6 GB limit and one
compiler process at a time.


### Q181. Exact-table direct translation and reflection

The exact PTE PMA relation supplies checked reads and protection
denials for actual Bare and Sv39 address translation. The forward
theorem constructs a paired source and generated translation for
any supported RAM aperture. The reverse theorem reflects an
actual Sail run back to the same physical address or fault, PTE
read trace, and direct TLB state. The exact translation control
relation holds at reset and is preserved by register frames.

### Q182. Word-aligned fetch with exact PMA

At word-aligned PCs on the full board, related states and a coherent
source instruction cache yield paired fetches for a base word, a
compressed halfword, or a translation, PMA or PMP fault. The
successful proof supports each coherent source cache choice. The
total construction chooses permitted RAM reads. The result
preserves the matching direct TLB, memory and unrelated registers.
Determinism reflects an actual generated word-aligned fetch back
to the source result. The reset instance derives the fetch guards
and carries the exact controls beyond the first fetch for
arbitrary ROM and RAM images. The low PMA fault helper also
covers the other even PC residue.

### Q183. Floating-point sign and move instruction dispatch

The six sign-injection forms and four bit-move forms now dispatch
from raw matched fetch under the FP enable check. The clocked
proofs retain the waiting and reservation relation. The framed
integer-writeback theorem retains the old XREG macro API as a
specialization.


### Q184. Exact halfword and successful split fetch

The exact-table halfword read pairs the actual Sail fetch_bytes
with a coherent source cache hit or RAM read. At PC modulo 4 equal
to 2, the compressed path reaches actual Sail.fetch from the low
half alone. The uncompressed path composes successful paired
translations for both halves, including different physical
addresses. It preserves translation and bus order and permits
each source cache hit or RAM read independently.

### Q185. Raw misaligned AMO traps

The checked raw AMO.W/D dispatcher uses the fixed-board reachable
privilege and status guards. With PMM disabled for machine
effective privilege, misalignment raises the paired store/AMO
access fault before data translation. The round preserves the
exact fetch traffic, waiting and reservation relation.

Total exact-table fetch at PC modulo 4 equal to 2 still needs the
low-half PMP denial and the high-half fault branches. A high-half
fault must retain the successful low-half state and the walk
prefix of the second translation. General exact-table clocked
replay still needs a board boundary carrying the exact controls
through active dispatch and retirement.

Q181–Q185 passed the serial incremental Rocq 9.1.1 project build
with 913 registered proof sources. The build rechecked the floating
comparison dependents and covered aligned LOAD/STORE classifications
after the framed XREG and program coverage changes.


### Q186. Split fetch faults

At PC modulo 4 equal to 2, the low-half PMP denial now pairs actual
Sail.fetch with the exact source access fault. A failed high
translation after a successful low read preserves the low TLB,
reports the upper virtual address, and retains the actual high
walk's PTE trace. The source low half supports either a coherent
cache hit or a RAM read.

### Q187. Exact boundary and parametric replay

The exact board relation is established at reset and supplies the
related sampled state through the actual generated MIP update.
Its PMA, HTIF, translation cache, clock filters and MISA are
available at the sampled state for dispatch. The parametric replay
theorem reconstructs the source silent schedule from a supplied
one-round matcher and retains actual generated traces, waiting,
memory and registers by determinism, including the relaxed source
schedule.

### Q188. Split protection fault and clocked fetch trap

After a coherent successful low half, a successful high translation
followed by a PMP or exact PMA denial now runs the generated
two-half fetch to `F_Error`, with the high virtual address in the
trap context and both translation updates reflected in the endpoint.
A matched fetch fault at the sampled state can run the generated
trap and clock tick. The theorem relates the source labeled fault,
its silent system execution, and the exact boundary after the trap.

### Q189. Integer writeback and waiting idle

The exact integer writeback macro composes matched fetch and
dispatch with generated integer writeback, the retirement postlude,
and the exact boundary after a clock tick. A waiting hart with no
pending interrupt has a generated idle round and a matching silent
source round that preserve the same boundary.

### Q190. Total exact fetch at even PCs

On the fixed board with a 2 GiB RAM extent, the word-aligned and
split-width cases combine into a total match for an even PC under
the paging, PMP, MISA and executable-cache coherence profile.
The match runs actual generated fetch and identifies its result,
registers and trace by determinism. With the actual MIP sample,
the source fetch trace consists of successful RAM reads. Every
source fetch backed by RAM has the same observed bytes, decode
or fault, and TLB as the paired fetch. A successful source fetch
maintains instruction-cache coherence.

### Q191. Actual fault and WFI idle replay

From a reset-reachable, active boundary with no selected interrupt
and coherent instruction bytes, an actual sampled Sail fetch fault
replays to the same trap, translation-cache and clocked endpoint.
A supplied actual macro run agrees by determinism. A finite Sail
schedule of WFI idle rounds, selected by the actual sampled
should-wake observation and ordinary clock policy, now has an
exact related source schedule.

### Q192. WFI wake and waiting schedules

A generated true should-wake probe on sampled registers reflects a
nonzero source pending mask. A wake retires at the saved successor
PC, observes `HWfiWake`, and returns to a full exact boundary.
Finite schedules of admitted WFI idle and wake rounds realize the
related source transitions with the actual traces.

### Q193. Finite fetch-fault schedules

The round guard uses the actual generated active state, a sampled
no-interrupt dispatch, a sampled fetch fault, and the standard clock
policy. The matcher keeps the exact boundary, source reachability,
and source instruction-cache coherence. The schedule theorem threads
these conditions from any related reset-reachable boundary, with a
reset initialization corollary. Its source schedule also lifts to
the relaxed board semantics.

### Q194. Exact RAM permissions and aligned load composition

An access contained in board RAM has the matching successful PMA
check at the exact runtime table, with the physical range separated
from CLINT and signal regions. The aligned load macro now consumes
that result with matched fetch and data-translation frames, proving
the exact load retirement, RAM read, and clocked device endpoint
under the stated successful-access guards. The replay wrapper
constructs the actual data translation from the successful source
walk and its RAM trace, then closes the full exact boundary using
the loaded value, device tick, TLB, wait and reservation frames.

### Q195. Exact base ALU dispatch

The retirement theorem covers all six encoded base ALU families.
The actual sampled Sail fetch identifies the canonical source
fetch and decode, and the generated round retires with the full
exact boundary and a coherent source instruction cache.

### Q196. Exact aligned RAM store

A matched fetch and successful aligned RAM route yield the actual
generated store and the source drain-byte trace. The theorem relates
the exact post-store byte map and clocked retirement boundary at
all four access widths. Cache coherence follows when the write
range is disjoint from all cached instruction bytes.

### Q197. Mixed active exact replay

A single Sail-side predicate admits encoded base ALU and active
fetch-fault rounds. The proof threads reset reachability, exact
board relation and source cache coherence through the actual trace
and endpoint of each round. The reset specialization also produces
a relaxed source execution of the admitted finite schedule.


### Q198. An actual admitted round at reset

An image with an encoded base ALU at the reset PC runs the actual
sampled fetch and first clocked round under the mixed active guard.
The one-byte sparse RAM image of `ADDI x0, x0, 0` supplies a
concrete one-round schedule.

### Q199. WFI entry

An active M/S hart with no selected interrupt and matching sampled
WFI fetch executes the actual generated decode and WFI body.
The exact endpoint retains the saved successor PC, produces
`HWfiEntered`, and relates the source silent schedule. The actual
sampled-fetch wrapper derives the source fetch witness and preserves
I-cache coherence against the final RAM.

### Q200. Aligned LOAD PMP fault

After matched fetch and successful exact address translation, an
aligned RAM load rejected by PMP runs the generated access trap.
The proof matches the fault address and trace, retains the updated
TLB, and carries unchanged RAM and the exact boundary through the
clock tick. The exact ordinary trap finalizer is shared infrastructure
for further data-fault branches.

### Q201. Exact compressed ALU writeback

A certified compressed ALU encoding and matched sampled fetch
drive the actual generated compressed decode, lowered body and
clocked retirement. The theorem preserves the exact board endpoint
for these integer writeback families.


### Q202–Q204. Compressed ALU and exact scalar traps

Actual sampled compressed fetch reflects to a coherent source fetch
and dispatches the certified compressed ALU encodings. The exact
board relation and instruction cache remain related through the
clock tick. Naturally aligned LOAD and STORE now have complete
generated data translation traps for page and access faults. With
successful translation, an aligned RAM STORE rejected by PMP
retains the translated TLB and reports the original virtual address.

### Q206. Active interrupts at the exact boundary

An actual sampled generated interrupt selection reflects to the
source priority selector. All six supported lines have a matching
machine or supervisor trap, clock tick, direct TLB, instruction
cache, and reservation state under the reachable board profile.

### Q207–Q213. Raw aligned LOAD and STORE

After exact successful translation, PMP or PMA denial now yields the
matching clocked trap at every physical address. This includes a PMP
denial in an address range that permits PMA access outside RAM.
The reachable raw dispatch derives the exact source fetch from the
actual sampled Sail fetch and applies the matching translation-fault,
protection-fault, or successful RAM body. The successful STORE
requires the write range to be disjoint from cached instruction
bytes.


### Q205 and Q214. Mixed finite schedule and aligned data classification

The exact mixed replay handles base and compressed ALU, active fetch traps,
selected interrupts, WFI entry, WFI idle, WFI wake, and covered
aligned LOAD and STORE in an arbitrary order. The data dispatcher
first matches actual generated fetch and then selects the source
translation, protection, or retirement route. Its guard requires
aligned data addresses, the applicable machine pointer-mask
condition, RAM for allowed accesses, and no overlap between a
successful store and cached instruction bytes. The trap outcome
is derived, along with the final direct TLB, RAM, and clocked board
state. From reset, the resulting source schedule also executes in
the relaxed board.


### Q216. Exact JAL and JALR

Actual sampled fetch and decode now drive JAL and JALR through
clocked retirement. The aligned target, link register, direct
translation cache, reservation and exact instruction boundary
agree with the matching source run. The mixed schedule includes
both encodings.


### Q215 and Q219. Exact CLINT timer access

Actual sampled W8 LOAD at mtime or mtimecmp[0] has a matching
source CLINT transaction and clocked retirement at the exact
boundary. The mixed schedule includes both reads when the
effective privilege, pointer masking and PMP checks permit them.
The W8 mtimecmp[0] STORE bridge pairs actual virtual write and
source bus routing, records the complete new compare value and
the single MMIO transaction, and preserves RAM.

### Q217 and Q218. Actual WFI sequence and conditional branches

A sparse RAM image admits an actual WFI entry round and a subsequent
idle round from reset, preserving the saved successor PC. The two
rounds form a concrete instance of the mixed schedule.
All six base conditional branch encodings now have actual sampled
fetch and clocked retirement, including taken and not-taken paths.
The exact mixed replay includes these rounds.


### Q220. Exact fences

The checked FENCE.I, FENCE rw,rw and FENCE.TSO encodings now run
from actual sampled fetch through the generated fence body and
clocked retirement. FENCE.I clears the source instruction cache.
The other two retain the cache produced by fetch. The mixed replay
includes all three encodings.

The continuation through Q220 passed the serial incremental Rocq 9.1.1 project build with 957 registered proof sources.


### Q221. Clocked mtimecmp[0] store

The raw W8 mtimecmp[0] STORE now runs from actual sampled fetch
through the generated store, the matching source MMIO transaction,
and clocked retirement. The compare register is updated before
the tick. Both final states retain the RAM and the exact boundary,
including direct TLB, instruction-cache coherence and reservation.
The mixed replay admits this write under effective M privilege,
disabled pointer masking and PMP permission.

The continuation through Q221 passed the serial incremental Rocq 9.1.1 project build with 958 registered proof sources.


### Q223–Q228. Compressed control flow and integer writeback

The exact mixed replay handles C.J, C.BEQZ, C.BNEZ, C.JR and
C.JALR after actual sampled compressed fetch. It matches branch
selection, masked indirect targets, and the two-byte C.JALR
link. Encoded RV64M, raw LUI and AUIPC, and all seven Zba
register operations now retire on the same board. The Zbb/Zbs
route uses a decoded-instruction certificate with a Sail decoder
trace that reads only MISA, and replays that trace after fetch.
The exact actual-fetch integer writer is shared by the raw
upper-immediate and bit-manipulation dispatchers.

### Q229 and Q231. Faulting atomic instructions

A shared exact address-trap adapter composes a faulting active
body with the ordinary trap finalizer. Misaligned AMO.W/D,
LR.W/D and SC.W/D now take the generated load or store access
fault before data translation. The source macro retains only
the matching fetch transactions, and the updated direct TLB,
instruction cache, reservation and exact PMA boundary survive
the clock tick. The machine pointer-mask guard is explicit.

### Q233. Decoder access to related architectural registers

The stronger exact integer writeback theorem supplies the
related fetched hart to the active-opcode callback. The prior
integer writer is a specialization with the same statement.


### Q230, Q232 and Q234–Q236. Additional exact rounds

C.NOP and its immediate hints execute after actual compressed
fetch with x0 as destination. The mixed replay includes MRET and
SRET under the generated privilege and trap-control guards and
the reachable CSR profile. With floating point enabled,
FCLASS.S/D and FMV.X.W/D retire with matching integer writeback.
A shared exact floating-point result macro also relates
floating-register writeback, accrued flags, and clocked retirement.

The continuation checkpoint passed the serial incremental Rocq 9.1.1 project build with 971 registered proof sources.


### Q237 and Q238. Floating-register moves and SFENCE.VMA

Enabled FMV.W.X, FMV.D.X and all six sign-injection forms now
retire through the exact floating-register writer from actual
sampled fetch. SFENCE.VMA x0,x0 joins the exact mixed replay.
The separately checked matched-fetch form accepts arbitrary
selectors under the selected-VA canonicality guard and relates
the filtered direct translation cache.


### Q222. Exact software traps

ECALL, EBREAK and C.EBREAK now execute from actual sampled
fetch through the generated handler, selected machine or
supervisor trap target, and clock tick. The proof matches the
source cause, trap value, and fetch trace, and retains exact
PMA, waiting, reservation and instruction-cache coherence.


### Q239. Exact all-zero compressed illegal instruction

The all-zero halfword decodes to C_ILLEGAL in the configured
generated decoder and is rejected by source decode. Its actual
sampled fetch and trap now match source illegal-instruction
delivery, including zero trap value, the precise fetch trace,
and the exact boundary through the clock tick.


### Q240 and Q242. Floating-point arithmetic

FADD, FSUB, FMUL, FDIV, FMIN and FMAX in both precisions run
from actual sampled fetch through exact floating-register
writeback, accrued flags and the clock tick. The guard checks
the actual Sail FP-enable state and, for the four binary
arithmetic families, resolves the encoded or dynamic rounding
mode. It also supplies agreement of the active source evaluator
with SailFloatOps for the instruction and operands. The
evaluation premise is reflexive with SailFloatOps itself.


### Q241. Actual selected SFENCE.VMA replay

A paired source and generated decoder certificate extends actual
sampled replay to arbitrary SFENCE.VMA register selectors.
The certificate uses a generated decoder trace reading only
MISA. The guard checks generated privilege, TVM and canonicality
of any selected virtual address. The generated flush and the
source filter produce matching direct TLBs at the exact clocked
boundary.

The continuation through Q242 passed the serial incremental Rocq 9.1.1 project build with 978 registered proof sources.


### Q245 and Q248–Q250. Exact floating-point rounds

Actual sampled fetch now dispatches FSQRT.S/D, the four fused
multiply-add encodings in both precisions, FCVT.S.D and FCVT.D.S,
and FEQ/FLT/FLE.S/D. The matched rounds retain exact result bits,
accrued flags, fetch traffic and clocked boundary. The guards use
the actual generated FP enable and applicable resolved rounding,
and a source evaluator agreement premise for generic FloatOps.
The new common FP-to-XReg finalizer carries accrued flags along
with the integer result.

### Q247 and Q252. Exact atomic RAM and retirement

The matched region proof identifies the generated PMA attributes
of any access contained in the board's RAM. The exact aligned
AMO protection check covers both widths and the actual generated
PMP and device routing probes. A shared translated atomic
retirement theorem takes the matching body, source data bus
trace, and post-translation cache relation. It closes the exact
board boundary with the new reservation, RAM, and clock.


### Q251. Exact FCVT.W.S

The symbolic FCVT.W.S decoder and actual resolved rounding
now compose with exact floating-point-to-integer retirement.
The source and Sail agree on integer writeback, accrued flags,
fetch traffic, and the clocked architectural state.


### Q243. Exact aligned LR.W and LR.D

Successful aligned LR.W and LR.D now complete the exact
sampled-fetch round for Bare and successful Sv39 data
translation. The source and Sail agree on the read bytes,
sign extension for LR.W, reservation installation,
the new direct cache, and the clocked architectural state.


### Q253 and Q254. Certified floating-point and integer conversions

The exact mixed replay accepts conversions between both FP
precisions and the four RV64 integer formats when the actual
fetched states have the paired decoded-instruction certificate.
It retains the effective rounding and FP-enable guards and the
source evaluator agreement premise for generic FloatOps.
A configured generated decoder witness checks FCVT.S.W with
RNE, x0, and f0.


### Q256. SC RAM permission and commit

The exact physical SC layer derives the W4 and W8 permission
checks, including the permission check used on a reservation
miss. It also checks the actual announcement and RAM commit on
a match, with the exact written bytes.

The checkpoint including Q243, Q245, Q247–Q254 and Q256 passed the
serial incremental Rocq 9.1.1 project build with 989 registered
proof sources.


### Q244 and Q246. Exact aligned atomic retirement

AMO.W/D and SC.W/D now replay through actual sampled fetch and
successful Bare or Sv39 data translation. AMO matches the returned
old value and updates the RAM word. SC checks permission for both
reservation outcomes, clears the reservation, and writes RAM only
on a match. Cache coherence requires disjoint cached instruction
bytes for each committed write.

### Q257 and Q258. Noncanonical atomic virtual addresses

Actual sampled LR.W/D and AMO.W/D now replay Sv39 faults on
aligned noncanonical virtual addresses. LR takes a load page fault.
AMO takes a store/AMO page fault. Both retain fetched instruction
cache effects and match the exact trap boundary.

### Q260. Noncanonical SC

Aligned SC.W/D on a noncanonical Sv39 address takes a store
page fault before reaching physical permission checks or
attempting a commit. Exact mixed replay matches the reservation
state and the fetched instruction cache through trap entry.


### Q259. Exact CSRRS reads of mscratch

In M mode, the actual sampled fetch and generated decode of
CSRRS with rs1=x0 now replay through integer writeback and
clocked retirement. A finite decoder check covers all 32
destinations, including the discarded x0 result.

The checkpoint through the checked Q260 replay cases passed the serial
incremental Rocq 9.1.1 project build with 995 registered proof sources.
The shared address-trap finalizer exposes the fetched direct TLB
relation to new callers, and its existing interface remains available.


### Q255. Raw FCVT.S.W decoding

Symbolic decode now discharges the fetched FCVT.S.W certificate
for every register field and legal encoded rounding selector.
The checked prefix module isolates the generated decoder
branches so the proof can be compiled within the project
memory limit. Actual FP enable, effective rounding and
evaluator agreement remain premises of the exact round.


### Q261–Q264. Cached Sv39 atomic faults

A generic direct-TLB bridge matches the actual Sail Sv39
translation fault for canonical aligned atomic virtual addresses
when the selected cached PTE denies permissions. There are no
PTE reads during the denied data lookup. The LR, SC, and AMO
rounds take the fetched TLB as their lookup input and match the
architectural page fault, its original virtual address, and the
exact clocked trap boundary.

### Q265. Clocked trap finalization with a data walk

The finalizer accepts separate fetch and data-walk bus runs
that leave RAM unchanged. It realizes their concatenation in the
source schedule and exposes the PTE-read projection of the actual
Sail instruction body. The source trap keeps the TLB installed
by fetch.


### Q266. Atomic structural walk faults

On a direct TLB miss, structural Sv39 walks now match for atomic
accesses. This includes invalid PTEs, malformed page-table paths,
and page-table read denials. The generated atomic translation
keeps the original address in the matched exception and leaves
registers and RAM unchanged, with the same projected PTE reads.


### Q267. Raw FCVT.D.W decoding

The exact integer-to-float round also accepts FCVT.D.W with
symbolic register fields and legal encoded rounding selectors.
The replay proves the actual double-FPU decode guard and uses
the established evaluator, writeback and retirement proof.

The checkpoint through the checked Q267 cases passed the serial
incremental Rocq 9.1.1 project build with 1005 registered
proof sources.


### Q270. Raw FCVT.S.WU decoding

The exact round now also derives the actual FCVT.S.WU
decode from arbitrary register fields and legal encoded
rounding selectors. It uses the unsigned 32-bit source
conversion and retains the actual single-FPU guard.


### Q272. Raw FCVT.D.WU decoding

The exact mixed replay derives actual symbolic decode for
FCVT.D.WU from the sampled fetch and double-FPU guard. The two
precisions now have raw decoding for both signed W and unsigned
WU, for all register fields and legal encoded rounding selectors.

### Q268. LR from sampled fetch through a structural walk fault

The exact round accepts LR.W/D with a checked structural walk
on a direct TLB miss. The actual generated instruction projects
to the same PTE reads, including the preceding fetch separately.
The trap keeps the fetched cache and TLB and preserves the
reservation.

### Q271. AMO from sampled fetch through a structural walk fault

The exact mixed replay accepts structural Sv39 walk faults
after aligned AMO.W/D execution under a matched walk
certificate. The generated PTE-read projection matches
the source walk and both sides take the same trap without
writing the target RAM word.


### Q273. Raw FCVT.S.L and FCVT.S.LU decoding

The single-precision 64-bit integer conversions now share a
symbolic decoder prefix and the exact conversion round. The
decoder checks the configured RV64 and single-FPU guards and
selects the signed or unsigned source format.


### Q274. Zero-source reads of mscratch

The same exact retirement proof now handles CSRRS and CSRRC
with rs1=x0, plus CSRRSI and CSRRCI with uimm=0. The finite
decoder check covers every destination in all four forms.
The previously checked register CSRRS entry remains available.


### Q275 and Q278. Terminal atomic PTE denials

The checked atomic walk bridges cover ordinary terminal leaf
permission denials and required accessed/dirty bits. The two
paths share the paired PTE reads through nonleaf descent, and
a source permission denial now selects the applicable generated
fault internally. Both return the exact architectural page fault
and the projected walk trace.


### Q279. Exact-board classification of source walk faults

The source walk and its successful RAM transactions now derive
the paired PTE witnesses. The exact board supplies the PMP and
PMA proofs for each successful or denied PTE read. The result
distinguishes structural faults from an otherwise well-formed
terminal leaf whose permissions fail.

### Q280. Atomic translation from a source walk fault

The exact board now derives the actual Sail Sv39 translation
fault for LR, SC and AMO directly from a source translation
fault on a canonical direct-cache miss, paired PMP/PMA state,
and the source RAM transaction run. It chooses structural,
permission, or A/D failure internally and preserves the exact
PTE-read projection and exception address.

The checkpoint through the checked Q280 proofs passed the serial
incremental Rocq 9.1.1 project build with 1017 registered proof
sources.


### Q276. Raw FCVT.D.L and FCVT.D.LU decoding

The remaining signed and unsigned 64-bit integer conversions
now have symbolic generated decoding for double precision.
Together with the W/WU and single-precision L/LU routes, the
mixed schedule covers raw integer-to-FP decoding for both
precisions and all four RV64 source integer formats.


### Q277. Single-precision FP-to-word decoding

Both FCVT.W.S and FCVT.WU.S replay using generated symbolic
decoding, requiring the actual FP guard and resolved rounding.
They share the exact integer writeback and accrued-flags proof.

### Q269. SC from sampled fetch through a structural walk fault

Aligned SC.W/D now replays the generated Sv39 structural
fault from actual sampled fetch using the matched walk witness.
The instruction trace projects to exactly the source PTE reads,
and the trap preserves the reservation and does not commit RAM.


### Q277b. Double-precision FP-to-word decoding

FCVT.W.D and FCVT.WU.D now derive the decoder certificate
from actual sampled fetch across all register fields. Their
round preserves the accrued flags and the architectural
sign extension of the 32-bit integer result.

### Q281–Q283. Actual atomic walked faults from source evidence

The mixed schedule now reconstructs the full sampled LR.W/D,
SC.W/D, and AMO.W/D instruction traces from a source walk
fault and its RAM transaction run. The actual generated
translation and instruction body use the same projected
PTE reads. The exact trap cause, fault address, reservation,
and fetched TLB are preserved. The round guards keep alignment,
canonicality, and the direct-cache miss, without a separate
paired-walk witness.


### Q284. Single-precision FP-to-long decoding

FCVT.L.S and FCVT.LU.S now derive raw symbolic decode and
share the exact accrued-flags and integer writeback round.
The proof checks the actual single-FPU and RV64 guards.

The checkpoint through the checked Q284 cases passed the serial
incremental Rocq 9.1.1 project build with 1031 registered proof
sources.


### Q287. Double-precision FP-to-long decoding

FCVT.L.D and FCVT.LU.D now derive their raw decoder certificate
through actual double-FPU and RV64 guards. The base F/D
integer-conversion group in both directions across W, WU, L
and LU now has symbolic generated decoding and exact round
composition.

The checkpoint including Q287 passed the serial incremental
Rocq 9.1.1 project build with 1034 registered proof sources.

### Q285. Exact RAM PMP denial for LoadReserved

For an aligned LR.W/D physical operand in exact board RAM,
the generated LoadReserved checks select the RAM PMA and
return a load access fault on PMP denial. The checked read
and its mem_read wrapper retain registers and RAM for all
aq/rl settings.

### Q288. LR virtual read after physical PMP denial

After successful address translation, the generated reserved
virtual read now takes the exact PMP denial in both widths.
Its fault context contains the original VA in Bare and Sv39,
and it retains the state produced by translation.

### Q286. Exact RAM PMP denial for StoreConditional

For both SC widths, a denied physical PMP check yields a
store access fault without an announcement or RAM commit.
The generated reservation-match and reservation-miss paths
both run the check and propagate the fault to the supplied
virtual-address exception handler.

The checkpoint including Q285, Q286 and Q288 passed the serial
incremental Rocq 9.1.1 project build with 1037 registered
proof sources.

Rocq Print Assumptions checked the Q285 physical read,
the Q288 virtual read, and the Q286 translate-and-write
denial. The Q285 read is closed under the global context.
The Q288 and Q286 theorems list only the existing generated
Sail plat_term_write hook.


### Q290. SC instruction-body PMP denial

After successful translation, the generated SC instruction
takes the denied PMP check for either reservation outcome.
The aligned virtual write returns the store access fault at
the original virtual address and retains the translated state.

### Q289. LR PMP denial from actual sampled fetch

The exact mixed round now covers aligned LR.W/D with denied
physical PMP in board RAM after successful Bare or Sv39 data
translation. The clocked round takes the load access fault
at the original virtual address while preserving the translated
TLB, cached instruction bytes and reservation.

### Q291. SC PMP denial from actual sampled fetch

The mixed round now covers aligned SC.W/D with denied
physical PMP in board RAM after successful Bare or Sv39 data
translation. The store access fault retains the translated
direct TLB and reservation, and leaves RAM unchanged.
Both reservation outcomes use this round.

The checkpoint through the checked Q291 cases passed the serial
incremental Rocq 9.1.1 project build with 1040 registered proof
sources.


### Q292. Exact RAM PMP denial for Atomic

The generated aligned AMO write-address check uses AccAMO
and the exact selected RAM PMA. It returns the store/AMO
access fault before emitting a write announcement or touching
RAM for either operand width.

### Q293. Exact StoreConditional PMA denials

The actual generated SC PMA path agrees with source denial
across the physical address space. A writable device region
still denies reservation access, and an invalid address
selects no region. With PMP permission, both reservation
branches propagate the access fault without changing state.

### Q294. Generated AMO PMP trap after successful translation

The generated aligned AMO body now composes successful
translation with the denied write-address PMP check and
recovers the original virtual address for the store/AMO
access fault. Its endpoint retains the translated state.

### Q296. Source atomic PMA eligibility

On the exact board, LR, SC and AMO PMA checks grant exactly
the physical intervals wholly in configured RAM, for every
supported access width. Other physical intervals select no
atomic permission. The three checks share one proof of the
board region layout and permission filter.


### Q295. AMO PMP denial from actual sampled fetch

The exact mixed round now composes aligned AMO.W/D with
denied physical PMP in RAM after successful Bare or Sv39 data
translation. It matches the store/AMO access fault, the
original virtual address, and the post-data direct TLB.
The failure does not change RAM or invalidate coherent
instruction bytes.

The checkpoint through the checked Q296 cases passed the serial
incremental Rocq 9.1.1 project build with 1045 registered proof
sources.

### Q297 and Q299. SC PMA denial after actual sampled fetch

The generated SC body and exact mixed round now match source
PMA denial after successful data translation with PMP permission.
Both reservation outcomes take the same store access fault at
the original virtual address. The denied target need not be RAM.
The post-data TLB and reservation are preserved.

### Q298, Q301 and Q302. LR PMA denial after actual sampled fetch

Source PMA denial and PMP permission now derive the actual
LoadReserved physical and virtual faults for both widths.
The exact mixed round takes the load access fault at the
original virtual address after Bare or successful Sv39 data
translation, retaining the translated TLB and reservation.
It covers denied physical targets outside RAM.

### Q300 and Q303. Exact Atomic PMA denial

The source AMO PMA decision now pairs with actual generated
Atomic PMA rejection across physical addresses. When PMP
permits the operand, the generated write-announcement path
reports the store/AMO access fault without changing state.
The generated instruction body converts that fault back to
the original virtual address after successful data translation.


### Q304. AMO PMA denial after actual sampled fetch

The exact mixed replay handles aligned AMO.W/D with denied
source PMA and allowed PMP following Bare or successful Sv39
data translation. The store/AMO access fault reports the
original virtual address and retains the post-data TLB and
reservation. The denied target need not be RAM.

The checkpoint through the checked Q304 cases passed the serial
incremental Rocq 9.1.1 project build with 1053 registered proof
sources.

### Q305 and Q306. Unified LR and AMO physical protection

A source PMP or PMA rejection now determines the corresponding
actual generated LR read or Atomic announcement failure.
The both-deny case preserves the generated PMP priority and
reports the same architectural access fault without touching RAM.


### Q307 and Q308. Unified SC physical and AMO sampled rejection

Both generated SC physical checks now match source protection
rejection with the actual check order in each reservation outcome.
The mixed AMO round uses a single PMP-or-PMA guard, including the
case where both reject. Its actual sampled fetch and translated
state match the previous individually covered rejection paths.

### Q309 and Q310. Unified sampled LR and SC protection faults

The mixed schedule now uses unified PMP-or-PMA denial rounds
for LR.W/D and SC.W/D alongside the AMO round. After successful
Bare or Sv39 data translation, the actual generated instruction
reports the original virtual address for the access fault and
retains the translated TLB. The proofs cover both simultaneously
denied protections and both SC reservation outcomes.

The checkpoint through the checked Q310 cases passed the serial
incremental Rocq 9.1.1 project build with 1059 registered proof
sources.


### Q312. Atomic bus-fault exclusion

On the exact board, PMA-eligible atomic RAM reads, writes and
AMOs cannot yield a BusFault. The exclusion consumes the bus
suffix and source proof shape of the atomic bus-fault rule.

### Q311 and Q314. Unified atomic data translation faults

The exact board now derives actual generated translation for
any source atomic data translation fault, including noncanonical
addresses, cached permission denial and failed walks. The
generated exception carries the original fault address and
the trace projects to the source PTE walk. The SC mixed round
now uses this single translation-fault route.


### Q313 and Q315. Complete aligned LR data dispatch

The exact source classifier derives the direct translation,
its RAM walk and the aligned atomic data outcome. The LR
round now selects retirement, a translation fault or a
physical protection fault internally from actual sampled
fetch. Its guard retains source decode, alignment and the
applicable machine pointer-mask condition.

### Q316. Complete aligned SC data dispatch

The SC round selects successful retirement or the exact
translation/protection fault using the concrete matched
source state. The cache frame is needed only for a
committed RAM write after a reservation match.


### Q319 and Q320. Decoded LR data dispatch

The handwritten decoder determines the raw atomic opcode.
For LR, the sampled round now chooses alignment from the
shared operand value and covers the early misalignment trap
or any aligned data outcome. The caller supplies the fetched
LR and applicable machine pointer-mask condition.

### Q317, Q318 and Q321. Atomic dispatch from the fetched instruction

The AMO round derives the concrete source data branch after
actual sampled fetch, with a cache frame only for successful
RAM writes. Its shared translation-fault route derives the
generated exception and PTE projection for all source faults.
Decoded SC uses the aligned source classifier or the early
misalignment trap according to the shared address register.

### Q322. Complete encoded AMO data dispatch

The AMO round now chooses an early misalignment trap or a
complete aligned source outcome from the shared address
register. The mixed schedule replaces its previous individual
AMO outcome guards with this round. The cache guard applies
only to a permitted RAM write.

The checkpoint through the checked Q322 cases passed the serial
incremental Rocq 9.1.1 project build with 1071 registered proof
sources.

### Q323–Q325. Generated machine PMM and decoded AMO

The configured Sail model disables Smmpm. The generated `mseccfg`
legalizer preserves the old PMM field, and exact-PMA reset starts with
machine PMM disabled. The mixed replay still requires this field to be
disabled before using the machine-atomic cases.

The source AMO decoder determines the full raw encoding. The mixed
schedule now consumes the actual sampled fetch and its source decoder
result directly for LR, SC, and AMO. It retains the cache guard for
successful RAM writes.

The Q325 checkpoint passed the serial incremental Rocq 9.1.1 project
build with 1074 registered proof sources.

### Q327–Q332. CSR replay and decoded integer data

The exact mixed schedule now covers machine-mode `CSRRW mscratch` for
all source and destination registers. The generated CSR write body and
retirement proof are shared with the existing board theorem. The exact
round uses the actual sampled fetch and preserves instruction-cache
coherence, the exact PMA configuration, and the reservation relation.

For `mseccfg`, the low-level generated CSR write preserves PMM. The
configured generated Machine-mode CSR access test rejects the CSR, and
both register and immediate execution return `Illegal_Instruction`
without writing registers. RocqVM rejects reads and writes to the same
CSR in every privilege mode. These execution results leave the exact
board trap composition as a separate obligation.

For scalar loads and stores, a successful source decode determines the
major opcode and packages the existing exact aligned encoding when the
physical route is supplied.

The checked Q327–Q332 cases passed the serial incremental Rocq 9.1.1
project build with 1080 registered proof sources.

### Q333–Q340. Shared CSR trap and source-decoded replay

The exact illegal-instruction postlude is shared by the compressed
all-zero case and machine-mode `CSRRW mseccfg`. The latter pairs the
actual sampled fetch, generated decode and execution, and the source
CSR fault. Both models receive the original instruction bits as the
trap value. The mixed schedule consumes a decoded register CSRRW and
selects `mscratch` retirement or `mseccfg` trapping from the CSR address.
The source decoder determines the raw encoding for all register and
immediate CSR operations.

The aligned integer-data round can consume source-decoded load and
store instructions with the existing physical-route obligations. A
chain of clocked steps carrying their full control frames preserves
machine PMM from exact reset. The mixed schedule still requires the
per-round machine PMM premise where applicable.

The checked Q333–Q340 cases passed the serial incremental Rocq 9.1.1
project build with 1086 registered proof sources.

### Q339, Q341–Q342. Misaligned RAM fragments and framed schedules

An odd halfword wholly inside board RAM receives a generated `CanSplit`
PMA result with granule exponent zero and a two-byte, two-piece plan.
For a successful misaligned integer RAM access with one virtual
fragment, the exact PMA table instantiates the generated fragment loop
and matches the source load, ordered RAM bus transactions, and result
bytes. This theorem covers the memory operation. Instruction retirement
and mixed scheduling remain separate composition steps.

Clocked chains supplied with full control frames produce actual Sail
schedules with machine PMM disabled at each input, starting at exact reset.

The integer RAM load macro shares addressing, writeback, and retirement
across data traces. The aligned theorem instantiates the same macro with
its original single read transaction.

### Q344–Q350. Exact RAM load retirement and further fragments

Successful direct source read ranges have successful ordinary bus
transactions. The single-fragment misaligned LOAD composes the actual
matched fetch, paired translation, and exact RAM read with clocked
retirement, preserving the exact board boundary and cache coherence.
The Bare decoded dispatch is recorded in Q351–Q357.

The exact PMA RAM check supports contained byte lengths one through eight.
Two successful cross-page LOAD fragments now match the source walk/read
order, combined bytes and generated virtual read. A successful misaligned
one-fragment STORE matches the generated write to the source buffer and
its ordered byte drain. The two-fragment and STORE results cover the data
operation, with board-level retirement composition still in progress.

The new modules and shared load macro passed standalone Rocq 9.1.1
checks. This checkpoint registered 1095 proof sources.

### Q351–Q357. Verified decoded routes and BEXT

An all-off PMP table permits the source Machine-mode checks for in-RAM
chunks. The matched cross-page exact board LOAD now preserves the full
board boundary and the instruction-cache relation after both reads.
From actual sampled fetch and successful source decode, the Bare
misaligned LOAD and paged cross-page LOAD both have exact rounds.
The latter derives the generated split from page room and the source
route supplies the two successful RAM translations and permissions.

The pure BEXT proof matches the generated decoder for every choice of
three register fields. Source decoding also determines those fields
and the generated constructor. The exact board wrapper is being checked
separately. The new LOAD rounds and decoder lemmas passed standalone
Rocq 9.1.1 checks. Mixed-schedule wiring is part of the project recheck.

### Q326, Q358–Q367. Decoded replay and read fault evidence

The register BEXT round accepts actual sampled fetch and successful
source decode. It builds the generated decoder result for arbitrary
source and destination registers. The single-fragment misaligned LOAD
round accepts Bare and paged effective modes, and the earlier Bare
admissibility implies its generalized guard.

When a cross-page LOAD succeeds in the first RAM fragment and fails in
the second translation, the virtual data run matches the source trap
classification and high virtual address, retaining the low fragment's
direct TLB state. The configured trap handler accepts the actual
reported instruction offset while preserving the original exception
and trap value. The exact active finalizer uses this handler frame.

Successful served source read chunks determine their PMP checks and RAM
containment. A served singleton misaligned LOAD provides the exact
board route from the source result and bus trace, including the served
translation walk. These additions passed standalone Rocq 9.1.1 checks.

### Q368–Q370. Mixed replay of served loads and high faults

The single-fragment misaligned LOAD guard uses a successful served
source LOAD trace. It is equivalent to the prior guard with explicit
translation, PMP, and RAM range facts. The board round for a served
cross-page high translation fault matches the actual sampled fetch and
LOAD retirement path through both model executions. Its trap records
the high virtual address and retains the direct TLB state after the
successful low fragment. Paged effective privilege supplies the PMM
condition without an extra Machine-mode premise in this fault guard.

The mixed replay now uses the served singleton LOAD, successful
cross-page LOAD, high translation fault, and decoded BEXT rounds. The
mixed replay module passed its standalone Rocq 9.1.1 check with all four
entries. The serial Rocq 9.1.1 project build passed with 1116 registered proof
sources. `Print Assumptions` reports that the source-decoded BEXT proof
is closed under the global context. The served singleton LOAD and
cross-page high-fault round proofs depend on existing generated Sail
externs for floating point, terminal output, and random bits.

### Q371–Q374. Low-fragment and singleton LOAD faults

A served cross-page low translation failure stops both data executions
before any high translation. The exact sampled round takes the trap at
the original virtual byte address and preserves the TLB from the matched
fetch. A separate exact round uses the computed singleton plan for a
paged misaligned LOAD and has the same address and TLB observations.
Both rounds use the configured offset-aware trap finalizer.

For a source cross-page `LoadFault ExcLoadPageFault`, the source trace
likewise determines whether the failure occurs in the low walk or after
a successful low translation and low read. The high case retains the
intermediate TLB and orders the two walks around the low read.

The mixed replay admits both new fault rounds. The serial Rocq 9.1.1
project build passed with 1120 registered proof sources.

### Q375–Q377, Q379 and Q382. Served cross-page outcomes and physical denials

The served cross-page page-fault policy recovers the failing walk from
an actual source outcome and RAM bus trace. A high fault also determines
the low physical fragment, the successful chunk checks, and its ordered
RAM read prefix. The checked sampled wrapper chooses the page by the
fault address and reuses the exact low or high round. A successful
served two-range read likewise decomposes into two served singleton
reads joined at the intermediate TLB.

The exact PMA fragment lemma covers byte lengths one through eight and
matches a low-fragment PMA fault in the actual split LOAD. The RAM PMP
fragment lemma matches each successful read before the first denied
chunk and reports that chunk's virtual fault address with the
post-translation TLB. These new modules passed standalone Rocq 9.1.1
checks.

### Q356, Q380–Q381 and Q384–Q385. Matched STORE retirement and further cross-page LOAD rounds

A singleton misaligned RAM STORE with matched fetch, address generation,
and translation now has paired source and generated retirement. It uses
the exact write plan, source store-buffer drain, and the same bytes in
the final RAM. Control and device frames hold through the successful
postlude.

For a served successful cross-page LOAD, each singleton trace yields a
served walk, allowed RAM chunk checks, and exact physical containment.
The converse reconstructs the source LOAD from the explicit routes,
so the served-source guard can take their place in the mixed replay.
The sampled low-page PMA fault traps at the initial virtual address
and retains the TLB after its successful low translation. A served
singleton source page fault also supplies the existing sampled translation
fault round directly.

### Q383 and Q386. Reference fetch for page faults and low-fragment PMP rejection

The branch-free served page-fault guard supplies a reference source
fetch for the related hart. Coherent RAM fetch observation determinism
identifies its TLB with the TLB of the actual matched fetch. The source
fault then determines the low or high branch, and mixed replay uses
that exact trap round. The existing direct translation-fault entries
still cover both page and access faults.

For low-fragment RAM PMP rejection, both executions finish the same
served low translation and the same successful chunk prefix. The
actual split LOAD returns the denied chunk's virtual address and the
updated TLB. The successful prefix carries the source RAM transaction
invariant for board scheduling.

The singleton misaligned paged LOAD also uses the exact PMA fragment
result. Its generated `vmem_read_addr` stops after the served walk,
reports the singleton virtual address, and retains the updated TLB.
The mixed replay module passed its standalone Rocq 9.1.1 test with
the Q380–Q385 entries. The serial Rocq 9.1.1 project build passed
with 1134 registered proof sources.

### Q388–Q396 and Q398. Singleton and split physical LOAD faults

The exact mixed replay adds paged singleton PMA rejection, cross-page
RAM PMP rejection in either fragment, and high PMA rejection after a
successful low RAM read. Each round retains the exact TLB from the last
successful translation. The PMP proofs record the successful read
prefix and calculate the trap value from the denied chunk address.
The checked singleton PMP data proof composes the actual
`vmem_read_addr` and source LOAD through the corresponding chunk fault.

The served source access-fault decomposition distinguishes direct
translation failure, PMA rejection, a denied chunk or an explicit
out-of-range RAM response, and a successful prefix with a failing
remaining range. The split classification additionally recovers the
served successful low RAM route before a high fault. When the source
PMA identifies a fragment as main memory, the physical checks lie
inside RAM. A served chunk fault in this case gives a PMP denial.

The mixed replay and new classification modules passed standalone
Rocq 9.1.1 checks. The serial Rocq 9.1.1 project build passed
with 1144 registered proof sources.

### Q397 and Q399–Q400. Replay actual served access faults

The sampled singleton PMP round shares the same matched board trap
proof as the low split PMP round. A served paged singleton source LOAD
access fault now selects the translation, PMA, or RAM PMP route from
its transaction trace and exact hardware state.

The cross-page access-fault round uses reference-fetch determinism to
match the source TLB with the actual sampled fetch TLB, then selects
the appropriate low or high route. Both new served rounds retain the
fault address and final TLB from the source result. The RAM PMP routes
require MainMemory for a failing physical fragment. Each new round
passed its standalone Rocq 9.1.1 check.

The mixed replay module passed its standalone Rocq 9.1.1 check with
the three new access-fault entries. The serial Rocq 9.1.1 project
build passed with 1147 registered proof sources.

### Q402, Q404 and Q406. Bare misaligned LOAD and STORE replay

For a misaligned Bare LOAD with pointer masking disabled, the exact
board pairs PMA denial and RAM PMP rejection. Both models retain the
fetch TLB and report the denied address. The PMP branch also retains
the successfully served chunks before the denied request.

For a source-decoded misaligned Bare RAM STORE, exact matched fetch,
address setup, source buffer drain, Sail write and retirement produce
the same RAM bytes and final board boundary. The STORE round handles
halfword, word, and doubleword widths. Its write-range guard preserves
instruction-cache coherence for the actual matched fetch cache.
Both added rounds passed standalone Rocq 9.1.1 checks.

The served-source Bare LOAD access-fault guard recovers the appropriate
PMA or RAM PMP route from the actual source result. The source
cross-page STORE fault lemma identifies a low fault before any drain or
a high fault after the ordered low-fragment drain. A high fault keeps
the updated TLB, and the source trap carries the empty result buffer.

### Q407 and Q409–Q410. Replay a served singleton RAM STORE

A singleton misaligned STORE retains the actual data-translation TLB
and commits the write to its translated physical address. The matched
proof supports both Bare and paged effective modes, and the sampled
round checks cache disjointness at that physical address.

A successful source STORE from an empty buffer with a nonempty result
buffer identifies the RAM route. Its served trace is the exact
translation walk, and the pending byte entries identify the full write
interval. The converse reconstructs the source outcome from the
explicit RAM route, so the two guards are equivalent. The mixed replay
uses the served-source guard.

The actual source and generated split STORE data runs now agree for a
high translation fault after a successful low RAM write. The low bytes
are visible to the high walk. The result retains the resulting RAM,
the post-low TLB, and the high virtual trap address. The data proof
allows the low write to affect a high-walk PTE.

The mixed replay module passed its standalone Rocq 9.1.1 check with
the served singleton STORE and Bare LOAD access-fault guards. The
serial Rocq 9.1.1 project build passed with 1158 registered proof sources.

### Q413, Q415 and Q416. Trap replay after split STORE data access

The generated split STORE exits at the first failing translation and
preserves input RAM when that is the low translation. The new
memory-changing trap finalizer uses the RAM produced by the active
instruction for the generated handler, clocked replay and exact
board boundary.

The sampled STORE high translation fault composes the actual matched
fetch, a served low walk followed by a committed low RAM write, and a
served high walk on the updated RAM. The exact round traps at the high
virtual address and retains the TLB after the low translation. The
cache guard covers the committed low interval, while writes to the
high walk's page-table memory are allowed. The new modules passed
standalone Rocq 9.1.1 checks.

The mixed replay module passed its standalone Rocq 9.1.1 check with
the sampled high STORE translation-fault branch. The serial Rocq 9.1.1
project build passed with 1162 registered proof sources.

### Q411, Q417 and Q419–Q422. Split STORE success data and early page faults

Successful cross-page STORE data runs match both RAM fragments. The
first write and drain precede the high walk. The successful source
result retains the last fragment's buffer and the high translation's
TLB. The generated run agrees with the RAM contents after its high
write.

A paged misaligned STORE whose first translation fails now has a
sampled exact round for the single-page and split cases. Both source
and generated execution trap at the first fragment address and keep
RAM and the fetch TLB. A served source page fault with that address
and TLB determines the same route. A separate proof derives MainMemory
from the successful served low fragment rather than supplying a PMA
region witness. These modules passed standalone Rocq 9.1.1 checks.

The high STORE page-fault round now also accepts the actual served
source fault and derives its low RAM write, high walk, and updated
memory. Its cache guard refers to the committed low range. A served
successful split STORE with a nonempty final buffer likewise yields
both physical routes. The served data phase ends on RAM updated by
the low drain, and the final buffer identifies the high write.

### Q425 and Q427. First-fragment STORE PMA denial

A singleton STORE and the first fragment of a split STORE both match
exact PMA denial after a successful translation. The source and Sail
trap at the first virtual address, retain the successful data TLB,
and preserve RAM. The sampled guard uses the source PMA result and
requires Machine PMM to be disabled only for effective Machine mode.

The mixed replay module passed its standalone Rocq 9.1.1 check with
the served early and high STORE page-fault guards and initial PMA
denial. The serial Rocq 9.1.1 project build passed with
1174 registered proof sources.

### Q414, Q424, Q426 and Q428–Q434. Successful split STORE and physical STORE faults

The sampled successful split STORE uses the actual served source
result. Both translations and writes agree, with the low bytes present
before the high walk. Exact cache closure uses the physical intervals
of both writes. The final RAM and TLB correspond to the high write and
translation.

The initial PMP fault and high PMA/PMP fault rounds preserve all
successful translations and previously committed RAM bytes. An initial
PMP fault leaves RAM unchanged. A high physical fault retains the low
commit and does not issue a high memory write. PMP trap values use the
denied physical chunk offset from the fragment VA. The source ACCESS
fault decomposition records translation, PMA and PMP failures and
an explicit I/O bus-fault outcome.

The mixed replay module passed its standalone Rocq 9.1.1 check with
the served split STORE success and all three new physical STORE fault
rounds. The serial Rocq 9.1.1 project build passed with 1188 registered
proof sources. A focused assumption
check of four STORE rounds reports existing generated Sail externs
and the library `Eqdep.Eq_rect_eq.eq_rect_eq` principle.

### Q435–Q436 and Q438. Replay served STORE access faults

The exact initial STORE access-fault round takes the source fault
classification, VA, TLB, and served transaction trace. It supports the
first fragment of a split STORE and a singleton STORE. The high round
uses the actual source result plus a successful bus prefix containing
the low commit, then selects the high translation, PMA or RAM PMP
fault. The high trap retains the committed RAM and the source TLB.

The source I/O residual has an exact first failed write, leaves the
failing fragment's RAM unchanged, and returns an empty buffer in the
RAM-only abstraction. Replay through actual board device handlers
remains a separate obligation.

The mixed replay module passed its standalone Rocq 9.1.1 check with
both served STORE access-fault rounds. There are 1192 registered
proof sources.

### Q437 and Q440–Q443. Actual singleton read and read-only STORE prefixes

The reverse data proof reconstructs a successful misaligned singleton
RAM LOAD from the actual generated virtual read and its matching
translation. It identifies the source bytes and TLB and supplies the
served source bus trace. Its RAM containment and access permissions are
explicit premises.

Independent run inversion extracts the successful
`translate_and_read_value` from the actual singleton `vmem_read_addr`
run when the configured prefix establishes a single fragment and
disables memory triggers. Bind inversion then extracts the actual
`translateAddr` and `mem_read` runs and their trace concatenation.

The read-only STORE guard obtains its initial access-fault descriptor
from the actual served source trace. The mixed replay includes this
additional guard. Its standalone Rocq 9.1.1 check passed, and the proof
roster contains 1197 source files. The preceding 1192-source roster
also passed the full serial build.

### Q439, Q444, Q445 and Q448. Unified STORE faults and reverse LOAD data

The mixed replay guard for served misaligned STORE access faults
selects initial or high replay using the actual matched fetch and
served source trace. The high branch requires instruction-cache
disjointness for the committed low write. It preserves that write
and selects the subsequent translation, PMA or RAM PMP fault.

A successful actual singleton `vmem_read_addr` now determines its
translation without a caller-supplied subrun. On the exact board,
with RAM containment and accepted physical checks at the reflected
physical address, it determines a successful served source LOAD,
the bytes returned to Sail, the PTE-read projection, and the final
RAM and TLB relation. Execution-level inversions also expose the
actual default access-info computation, transformed address, virtual
read and destination write. The execution inversion retains the
generated error-result branch explicitly.

Two served source runs over the same RAM have the same successful
scalar chunk results. For a translated singleton this also fixes
the source read transactions and TLB. The 1197-source serial Rocq
9.1.1 project build passed. The mixed replay check also passed with
the unified STORE guard. There are 1201 registered proof sources.

### Q450 and Q452–Q454. Actual LOAD entry and active execution

The generated LOAD setup now reflects the source effective privilege,
unmasked virtual address and paging state under the related-hart and
disabled-PMM hypotheses. Composing setup with reverse singleton RAM
data yields the served source LOAD directly from an actual successful
`Sail.vmem_read`, with the returned bytes and related TLB endpoint.

The executable LOAD inversion also exposes the actual destination write
and establishes its source register update at a related read endpoint.
Given the matched interrupt, fetch, decode and landing-pad prefix of
an actual active base step, active-step inversion extracts the
instruction body that ran. Its direct-execution case identifies the
body outcome and endpoint.

All four modules passed standalone Rocq 9.1.1 checks. The preceding
1201-source roster passed its full serial check. The roster now has
1205 proof sources.

### Q455–Q457. Reflect LOAD writeback and the actual retirement postlude

The actual generated instruction body for a misaligned singleton
RAM LOAD now yields source bytes, a served source read trace, the
signed or unsigned destination value, and related register and TLB
state in the success case. The generated read error remains a
separate outcome of the inversion.

An actual scheduled macro run yields its active run after the matched
MIP update and retirement sample. For a successful actual active run
with the ordinary retirement postlude, the macro inversion identifies
the observed retirement, waiting flag, clocked endpoint and preserved
memory. The 1205-source serial Rocq build passed. These three new
modules passed standalone checks, bringing the roster to 1208.

### Q446 and Q458–Q463. Reflect a clocked LOAD retirement

From the actual sampled macro run and the matched fetch, the
misaligned singleton RAM LOAD reflection constructs a labeled
source retirement on a successful generated read. It identifies
the complete source fetch and data transaction list, the retired
hart and direct TLB relation, the preserved RAM, and the actual
Sail retirement observation. The proof uses the related paging and
counter profile, exact RAM route, admitted physical checks and
the matched fetch state. The same inversion records an actual
generated read error when the read fails.

The source determinism theorem covers arbitrary successful read
range lists served over the same RAM. The complete transaction
list, returned bytes and final TLB are equal. The actual generated
paged split LOAD inversion exposes both translated reads, their
intermediate state, the joined payload and the full trace. Its
source retirement pairing remains a separate proof.

The 1208-source serial Rocq build passed. Standalone checks passed
for the new reflection, source determinism and split inversion
modules. There are 1214 registered proof sources.

### Q464–Q472 and Q475–Q479. Split LOAD data and fault classification

Actual successful RAM fragment runs of length 1–8 reflect to source
ranges with the complete served trace, returned bytes and related
TLB. The split LOAD proof composes these fragments at the observed
intermediate endpoint. It establishes both source translations,
the combined source read with joined bytes, unchanged RAM and the
final TLB under the two explicit RAM route and permission premises.

The generated singleton LOAD error now reflects to an actual
translation or physical-read failure beneath the virtual read.
After related no-mask address setup, the read error yields an
observed architectural trap. The macro retirement inversion
distinguishes that trap from the source retirement case. A separate
inversion gives the actual failed translation or read subruns,
including the generated fault-address computation and trace.

The aligned RAM LOAD proof reconstructs the exact source data read,
destination write and clocked retirement from actual Sail execution.
Its retirement trace has one aligned data read after the translated
page-table prefix. The 1214-source serial Rocq build passed, and the
1217-source build including singleton trap classification passed.
The subsequent data and aligned-retirement modules passed standalone
checks, bringing the roster to 1224.

### Q474–Q498 and Q501. Observed RAM LOADs at the exact board boundary

The observed RAM LOAD theorem chooses the aligned, single-fragment
misaligned, or cross-page proof from the source access plan. An
actual Sail retirement under the matched fetch and RAM route
determines a source labeled retirement and a complete clocked
source-board execution. It also establishes the exact final board
relation, including devices, direct TLB, controls, and preserved RAM.
The matched served fetch itself supplies fetch route success.
The split proof uses the actual intermediate state for the high
translation and classifies an actual low or high read error as the
observed architectural trap. Outcome uniqueness separates those
errors from the observed retirement case.

Actual successful protected RAM reads supply the source accepted
physical checks. The aligned case also derives physical alignment
from the source translation. The standalone aligned data corollary
needs only that the actual served translated start is at or above
RAM base, and derives exact span containment from the observed
physical read. The combined board theorem still uses its RAM route
condition.

The source chunk determinism proof now covers successful and
faulting served chunks. The singleton virtual STORE inversion
extracts the actual translated write and its exact prefix trace.
The serial Rocq build passed with 1237 source files. The combined
LOAD theorem, aligned data corollary, and singleton STORE inversion
also passed standalone checks, for 1240 registered proof sources.

### Q499–Q529. Actual RAM STORE retirement at the exact board boundary

The reverse STORE execution proofs expose the actual source register,
effective address, translation, address phase and value phase. The
virtual write inversions retain the exact singleton or split subruns
and generated trace. In the split case the high translation starts
from the actual low write endpoint, including its committed RAM.
A low error and a high error are distinguished by the actual
generated runs.

The observed successful RAM address phase identifies the accepted
source protection checks. For an actual successful address phase
whose served translated start is at or above the RAM base, the exact
PMA table also determines that the full span is in RAM. The source
write and drain are reconstructed with that lower-bound route
condition applied only to served translations. These results cover
aligned, misaligned singleton and split ordinary STORE.

The combined STORE boundary theorem selects those three cases from
the source access plan. Its success branch constructs a source
labeled retirement, the exact ordered commits and final RAM, a
complete clocked source-board execution, and the final board and
direct TLB relations. Its error branch retains the actual generated
virtual write error at the matched instruction entry.

The 1240-source serial build and focused assumption audit passed.
The audit reports existing Sail externs and the standard library
`Eqdep.Eq_rect_eq.eq_rect_eq` principle. All new STORE modules and
the combined boundary theorem passed standalone checks. The proof
roster now has 1267 source files.


### Q530–Q552 and Q554. Reachable RAM retirement and STORE fault phases

At the ordinary LOAD boundary, all three access plans now use the
same lower-bound RAM routing guard. An actual successful access
derives full span containment for each served translation. At the
STORE boundary, the actual virtual error identifies an observed
architectural trap. Observed retirement selects the source retirement
branch by uniqueness of the macro outcome.

The exact board reverse LOAD and STORE retirement theorems now take
the established reset reachability and instruction-cache coherence
invariant and return it at the matched endpoint. Actual active
dispatch and outcome uniqueness derive absence of a pending source
interrupt. The source machine profile follows from reset reachability.
The interface still takes the matching actual base fetch, a RAM route,
and the machine pointer-masking guard when effective privilege is M.
For STORE, disjointness of each served data write from the live
instruction-cache bytes gives coherence of the committed RAM.

The actual STORE error decomposes into translation, address and value
phases. A served translation fault exposes the matching source cause,
virtual address, walk, and direct TLB. In a split STORE the low
translation fault preserves the entry state. The high translation
fault starts with the committed low bytes and preserves that RAM.
The other branches retain the actual physical-error subruns after a
successful translation. All branches expose the order of the actual
generated write subruns.

The reachability, active-dispatch and fault-phase leaves passed
standalone checks. The proof roster has 1278 source files.


### Q553 and Q557. Served source fetch and complete split STORE entry

A coherent served source base fetch determines the exact word,
translation cache and instruction-cache bytes of a matching generated
Sail fetch. The matching theorem can retain the caller's source
transaction list even if another coherent source run obtains some
bytes from a different cache-versus-RAM route.

The split STORE fault reflection now starts at the actual generated
`vmem_write` call. It recovers the inner split address run, the default
access information, the exact generated trace and the instruction
offset. Translation faults still identify either the original low
fault or the high fault after committing the low bytes.

Both files passed standalone checks. The focused assumption audit
for the Q554 reachable LOAD, reachable STORE and split fault theorems
passed. It reports existing Sail externs and the standard-library
`Eqdep.Eq_rect_eq.eq_rect_eq` principle. The roster now has 1280
proof sources.


### Q556 and Q558–Q570 and Q573. Finite observed RAM schedules from reset

A finite schedule of covered ordinary LOAD and STORE retirements now
replays from the exact board reset. Each realized round retains the
source labeled retirement and ordered bus transactions, the actual
Sail macro observation, the clocked source-board execution, and the
exact related boundary at the next round. The replay also lifts to
the relaxed source board. The input may use the served source fetch
and raw opcode and funct3. The proof derives the exact LOAD or STORE
encoding and the sampled Sail fetch from those witnesses.

An observed retirement supplies the active-hart condition. Exact
dispatch supplies the absence of a pending source interrupt. The
read and write finalizers carry the full control-register frame.
The sequence derives machine pointer masking from reset and
preserves the disabled state at each round. RAM routing and STORE
disjointness from live instruction-cache bytes remain coverage
conditions.

A singleton actual STORE translation fault now retains the served walk,
the exact visible exception address and the unchanged RAM. The source
trap adapter consumes the reflected STORE fault and its served data
trace. It retains the final RAM of that trace, including the low commit
when the high translation faults in a split STORE. For LOAD, every
served source read-range outcome uses read transactions and preserves
RAM, including outcomes with a faulting tail.

The control-frame, round, finite replay, raw decode and fault adapter
leaves passed standalone checks. The proof roster has 1292 source files.


### Q571–Q572 and Q574–Q575. Actual STORE trap boundaries

The split translation-fault reflection now closes the observed
generated macro against the matching source trap. The first fault
preserves the original RAM. The second keeps the exact low commit
and the high fault reports its fragment virtual address. The proof
derives the accepted low write permissions from its actual success.

The singleton translation-fault reflection now closes the actual
macro through the source trap and clocked exact board boundary.
It covers aligned and misaligned singleton stores and preserves
the original RAM and direct TLB at a translation fault.

An actual errored write to a successfully translated, fully contained
RAM fragment determines the first denied source PMP check. The
reflected source access fault and generated trap agree on the
fragment fault address and the RAM after translation. The separate
RAM trace lemma allows an ordinary successful store to overlap
an instruction cache entry when the written value matches the cached
byte throughout the served writes.

These four leaves passed standalone checks. The raw sequence
assumption audit passed, and both raw encoding candidate lemmas
are closed under the global context. The serial full proof build
passed with 1296 registered source files.


### Q576 and Q578. Protection faults and compatible cache writes

The protected STORE fragment result now has a common source access
fault theorem for a served translation into a PMA-denied span or a
fully contained RAM span. On the RAM branch the result identifies the
first rejected PMP check. The proof retains the translated state and
the exact fault address reported by the generated trap.

The raw covered schedule now has a second cache route for ordinary
RAM stores. It accepts a served write to an instruction-cache byte
when the payload byte equals the cached byte at every overlapping
address. Both cache routes reuse the same reachable board proof and
sequence induction. The raw sequence still carries reset reachability,
the exact final boundary and disabled machine pointer masking.

The protection fault and cache-policy leaves passed standalone checks.
The proof roster has 1298 source files.


### Q561 and Q577–Q588. Framed data traps and mixed outcome schedules

The STORE fragment proof reflects an actual generated error to a served
source translation fault, a PMA-denied span, or a first denied PMP byte
in contained RAM. It retains the page-table walk, faulting virtual
address, the related translated state and RAM endpoint. The actual
macro trap also determines the erroneous `vmem_write` call for a
covered encoded STORE. The aligned and misaligned singleton PMP
proofs close the observed trap against the exact source board.

The split and singleton translation-trap proofs now retain the complete
Sail control-register frame and the exact source RAM and instruction
cache endpoints. The source RAM frame lemma recovers the reset
reachability and coherence invariant after any served round whose
data trace preserves the fetched cache bytes. The finite outcome
schedule interleaves covered raw ordinary retirements with supplied
framed RAM trap rounds and records the source outcome and bus trace
of each observed round in order.

The read-range proof now equates the first served translation walk
across two nonempty derivations and rules out confusion between a
first-fragment access fault and a successful chunk with a faulting
tail. Full direct read-range outcome determinism remains open.

The targeted trap-frame rebuild and full serial build passed with
1308 registered proof sources. The outcome-schedule and fragment-error
assumption audit reports existing generated Sail externs and the
standard-library `Eqdep.Eq_rect_eq.eq_rect_eq` principle.


### Q589 and Q591–Q595 and Q597–Q599. Reachable observed data faults

An observed synchronous trap and active hart now derive the absence of
a pending source interrupt. The encoded STORE trap proof inverts the
actual active execution and extracts the virtual write error before
requiring any physical data route. From a reachable source fetch it
constructs the exact generated fetch and related instruction entry.

The reachable singleton and split STORE translation-trap wrappers
restore the exact board invariant after the actual observed trap.
The split proof applies the cache condition to the actual data trace
and preserves the low commit on a high translation fault. Both retain
the control frame required to continue a finite outcome schedule.

The exact STORE protection replays now cover low and committed-high
PMP faults and PMA-denied spans, and both aligned and misaligned
singleton PMP or PMA faults. Accepted physical device spans remain
explicit alternatives. The corresponding LOAD fragment translation
inversion now returns the exact served source fault and generated trap
and retains the actual physical read error in its other branch.

The new leaves passed standalone checks. The proof roster has 1316
source files.


### Q596 and Q600–Q603. Deterministic read results and actual protection faults

All served direct source read-range outcomes are now deterministic
for a fixed RAM, source state and range list. The theorem equates
the entire source transaction list and its final outcome, including
successful bytes, precise fault address and final direct TLB. It uses
a common served head view and recurses on the range tail only after
both derivations have the same successful chunk result.

The paged LOAD fragment now reflects actual generated PMA or
contained-RAM PMP denial as well as a failed translation. It returns
the served source read trace, including any successful prefix before
the first denied byte, the exact virtual fault address, and the final
translated state and unchanged RAM.

The actual split STORE protection wrapper closes low and
committed-high PMA/PMP traps. Its successful-low witness supplies
the accepted low permissions internally. The actual singleton
wrapper closes either protection fault for both alignment classes and
keeps the explicit source store fault, observed trap and exact board
endpoint. Accepted physical device spans remain explicit residuals.

The serial full build passed with 1316 sources before this batch.
The new leaves passed standalone checks. The proof roster has 1321
source files.

### Q604–Q614. Actual LOAD traps and deterministic source STORE outcomes

The actual split LOAD translation-fault reflection now covers the
low fault and the high fault after a served low RAM read. It recovers
both exact source walk traces and the low read prefix in order. The
failing fragment determines the virtual fault address, and the high
case retains the updated TLB from the successful low translation.
The singleton translation-fault board wrapper handles aligned and
misaligned accesses and retains the exact source fault, interrupt
condition, board endpoint and cache state.

The actual encoded LOAD macro inversion classifies synchronous traps
through the real virtual-read error, with no premise selecting a data
route. The reachable version starts with the served source fetch and
recovers the generated fetch itself. In Bare mode the actual singleton
read phase now reflects PMA rejection or contained RAM PMP denial to
an exact source fault; the PMP case includes all served bytes before
the first denial.

The observed split STORE protection wrapper now exposes the source
`StoreFault` and full board controls alongside the actual trap and
RAM/ICache endpoint. At the source, execution of a fixed RAM bus trace
has a unique final memory. Ordinary writes, including partial I/O
replies and drains served by the RAM bus, have unique transaction
lists, results and endpoint RAM. All direct STORE range derivations
that are served by the same RAM also agree on the entire transaction
list, final buffer and TLB, fault address or success, and final RAM.
The range proof first fixes the served walk and then matches both
physical write results before applying the split drain.

The serial full build and public assumption audit passed for Q603
with 1321 sources. The newly registered leaves passed standalone
checks. The proof roster has 1331 source files.

### Q616. Singleton STORE protection traps preserve board controls

The observed singleton STORE protection theorem now also returns full
board control preservation at the actual Sail endpoint. It covers
aligned and misaligned PMA or contained-RAM PMP denial, retains the
actual error and trap label, and exposes the precise source `StoreFault`,
transaction list, TLB, RAM and ICache. The existing theorem statements
remain available as projections.

The Q614 serial full build passed with 1331 registered proof sources.
The updated Q616 providers passed their targeted dependency build.

### Q615, Q621, Q624, Q627–Q628 and Q631. Exact trap endpoints and scalar determinism

The observed split LOAD translation-fault board theorem now covers low
and high failures. The high branch places the actual served low walk
and reads before the high walk. It retains the mid-translation TLB and
unchanged RAM. Both branches match the actual macro's trap and final
clocked board boundary. Failed physical reads remain explicit.

The reachable singleton and split STORE protection wrappers start
with the served source fetch and recover the actual generated virtual
write error. In the covered protection cases they retain the exact
source `StoreFault`, full controls and reached boundary. Split faults
also distinguish an early fault from a high fault after a served low
write drain. Translation and accepted physical spans outside RAM are
explicit residuals.

The direct scalar LOAD and STORE determinism theorems now cover both
source access plans, including faulting native-width chunks as well as
range accesses. For the same initial RAM and state they fix the ordered
trace and final scalar result. LOAD preserves RAM and STORE fixes its
final RAM. For ordinary trap boundaries, the canonical endpoints and
clock frame determine the board controls once the actual trace's
`mseccfg` frame is known. A Boolean trace check has the corresponding
`Forall` specification.

The Q616 serial full build passed with 1331 proof sources and rebuilt
133 dependents. The new leaves passed standalone checks. The proof
roster has 1337 source files.

### Q618–Q620, Q623, Q625 and Q626. Reachable LOAD faults and STORE trap schedules

The paged singleton LOAD board wrappers handle actual translation,
PMA and contained-RAM PMP faults for aligned and misaligned accesses.
They identify the reported address, exact served `LoadFault` and
final data TLB. The misaligned wrapper also closes the reached board and
coherent ICache from the served source fetch and observed macro. For
paged accesses, effective PMM follows from active translation and the
reset-reachable profile. Full controls follow when the actual event
trace preserves `mseccfg`.

The split LOAD range reflection yields the exact source `LoadFault`
and complete bus sequence for low or high translation/protection
failure. The high phase starts at the TLB and RAM endpoint of the
actual served low read. The separate reachable translation wrapper
closes both reached trap boundaries and exposes actual failed physical
read residuals.

The reset schedule now admits observed singleton STORE protection
traps directly from a served encoded fetch, a served successful data
translation, and a denied PMA or contained-RAM route. It derives the
framed trap from the actual Sail macro and excludes conflicting served
translation results. Ordinary RAM retirements and existing framed
traps can be interleaved with these rounds.

The direct scalar determinism audit was closed under the global
context for LOAD and STORE. The checked board trap audits use existing
Sail externals and Eqdep, with no added project axioms. The new leaves
passed standalone checks. The proof roster has 1343 source files.

### Q622, Q629–Q630 and Q632–Q634. Finite schedules with observed data traps

The exact split LOAD board replay handles all six low/high translation,
PMA and contained-RAM PMP failures. It reconstructs the source's
served low read and failing high trace in order, and matches the actual
reported address, retained TLB, unchanged RAM and clocked boundary.
The split and aligned paged wrappers recover the actual generated fetch
and virtual-read error from the served source fetch and preserve the
reset-reachable boundary and ICache coherence. The split high route
starts in the served low fragment's TLB. Actual trace preservation of
`mseccfg` supplies the remaining board control frame.

The finite reset theorem now interleaves ordinary raw LOAD/STORE
retirements, covered paged LOAD traps of all three geometries, covered
singleton and split STORE protection traps, and supplied framed RAM
traps. It returns the ordered boundary and bus observations, the final
clocked board state and memory, and a relaxed RocqVM execution from
reset. The split STORE input carries its covered actual protection
case. Routes outside the stated data conditions remain separate proof
obligations.

The preceding serial build passed with 1343 sources. These six leaves
passed standalone checks. The proof roster has 1349 source files.

### Q617 and Q636–Q642. Trap classification from served physical routes

The actual Bare LOAD denial wrapper starts at the served fetch's body
state, preserves the exact source fault and generated trap, and closes
the clocked board boundary. Paged split LOAD now needs only the proved
PMA-or-RAM route for the low and high fragments. A successful actual
low read refutes PMA denial and supplies its RAM base and containment.
An early PMA denial can therefore occur below the RAM base. The older
low-base contracts remain available.

The singleton and split STORE wrappers now close both translation and
protection traps from actual served fetch and virtual-write witnesses.
The split result retains the committed-low memory on a high fault.
Their finite-round inputs supply allowed routes and the split cache
condition, without selecting a translation or protection branch.

The combined served-route reset theorem admits these cases alongside
the former mixed input and returns ordered observations and a relaxed
RocqVM execution with a matching final board boundary and memory.
The covered paged LOAD inputs still supply the actual `mseccfg` trace
frame, and split STORE still supplies low-route and cache conditions.

The preceding serial full build and public audit passed at 1349 proof
sources. The upgraded LOAD and STORE dependency cones and all new
leaves passed their checks. The proof roster has 1358 source files.

### Q643–Q656. Broad mixed replay and actual control frames

Raw LOAD and STORE trap input adapters use a served 32-bit instruction
and supported opcode and funct3. The extracted width and operands are
proved to decode to the same instruction. The raw reset theorem
retains each paired observation and final board memory. A new mixed
reset replay composes these raw rounds with the earlier exact-board
instruction families, including control flow, CSR, atomic, FP and WFI
rounds. Mixed rounds carry their actual machine PMM preservation
condition between the exact boundaries.

For split STORE traps, the source phase proof identifies the committed
low drain and the read-only high trace, or an unchanged RAM on an early
fault. A per-byte low-fragment cache check now implies post-trap cache
coherence. The raw split STORE schedule can use this concrete check.
A separate checked helper proves actual successful low STORE fragment
containment from the accepted-RAM policy.

For paged LOAD traps the actual active metadata, non-TLB body frame,
and canonical exception context now imply full board controls by
replaying the generated exception postlude. The reached singleton and
split board theorems use this conclusion without a trace-preservation
premise. The new raw paged LOAD schedule input includes this result in
all three geometries. The checked Bare setup leaf also exposes the generated address
phase from the actual virtual-read error.

The preceding serial full project build and public audit passed at 1358
sources. The upgraded provider cones and new leaves passed their
checks. The proof roster has 1370 source files.

### Q653–Q662. Accepted split STORE routes and Bare aligned LOAD traps

For split STORE traps, actual low-fragment success gives the base-address
condition for the later high phase. The accepted-RAM route policy and
the low-fragment byte cache check now suffice for the raw reset input.
Another raw split STORE input computes the low width from the virtual
page boundary. The equivalence between the computed geometry and the
existing split geometry is closed under the global context.

The reached Bare aligned LOAD theorem replays an observed protection
trap from a coherent served instruction fetch. It preserves RAM and
matches source and Sail trap, TLB, instruction-cache and board endpoints.
Its raw framed input uses the actual trace's security-configuration
frame for the full control correspondence.

The mixed served-route theorem lets the same reset execution contain
these split STORE and Bare aligned LOAD rounds, paged LOAD rounds using
the generated postlude, and previously covered instruction rounds.
The preceding frozen serial project build passed at 1370 proof sources.
The new leaves and upgraded split STORE cone passed their checks.
The proof roster has 1375 source files.

### Q667–Q669. Computed LOAD and STORE trap inputs in mixed reset replay

A paged LOAD input supplies the served routes for the source-computed
virtual range list. The proof derives the aligned, misaligned
single-fragment, or page-split geometry. After a successful first
fragment, the route condition for the second fragment uses the updated
TLB. The checked split STORE input computes its first width from the
virtual page boundary and retains the accepted-RAM and byte-cache
conditions. Both raw inputs derive the initial active hart from the
actual synchronous trap observation using deterministic WFI idle and
wake rounds.

The computed mixed replay admits these inputs alongside the existing
mixed board rounds. It preserves the sequence of Sail boundaries and
traces, matches the final board and physical memory, and produces a
relaxed RocqVM execution from reset. The preceding 1375-source serial
project build and the new leaves passed. The proof roster has 1379
source files.

### Q635 endpoint, Q663–Q665, Q671–Q672 and Q674. Actual LOAD endpoints and replay observations

The generated singleton LOAD address phase now exposes the exact body
endpoint of the observed virtual-read error. For a Bare misaligned
PMA denial, combining this phase with the exact source and board trap
retains the actual macro endpoint, trap TLB, labelled source step,
clocked board execution and next reachable boundary under the stated
sampled-body profile.

For Bare aligned LOAD, the PMP and PMA denial branches establish the
generated address phase from the matching source checks. The reached
proof identifies the canonical exception context at the initial body
state and derives full board controls by replaying the exception
postlude. The raw input derives that the hart started active and no
longer needs a trace frame. It can be admitted to the broad mixed
reset replay through the exact framed-trap interface.

The exact RAM outcome schedule also admits computed paged LOAD,
computed split STORE and fully framed Bare aligned LOAD alongside
the existing raw RAM rounds. It returns an ordered source observation
for each round, including its hart outcome label and bus transactions,
and matches the final RAM and relaxed board endpoint.

The observed synchronous-trap fetch bridge recovers the actual
sampled active prefix and generated fetch, including the served source
fetch result and its exact transactions, TLB and instruction cache.
The preceding 1379-source project build passed. A standalone audit
closed the computed LOAD geometry under the global context. The new
leaves passed their checks and the proof roster has 1387 source files.

### Q673 and Q676–Q678. Unified STORE trap routes and waiting rounds

A single raw STORE trap input now covers the Bare and paged singleton
routes and the split paged route. The paging bit and remaining bytes
in the virtual page determine the branch. Singleton inputs retain
the PMA-denied or contained-RAM route condition. Split inputs retain
the accepted-RAM and committed-low byte-cache conditions. The actual
trap observation supplies the activity fact. Both the exact labelled
RAM replay and the broad mixed replay admit this input.

The mixed reset replay also covers WFI idle and wake rounds when the
initial Sail hart is waiting for an interrupt. The sampled source
interrupt state determines idle or wake. Matching the actual macro
gives the typed WFI observation, preserves instruction-cache coherence
and machine pointer-masking configuration, and keeps the exact board
and physical memory boundary. These waiting rounds can be interleaved
with the computed data-trap and existing mixed instruction rounds.

The preceding serial project build passed at 1387 proof sources.
The new leaves passed their checks and the proof roster has 1391
source files.

### Q675, Q679, Q681 and Q683. Raw data-trap admission from the generated observation

The actual uncompressed execute-trap observation determines its 32-bit
instruction word and the corresponding generated base fetch. Combined
with the reachable fetch proof at even PCs, this recovers the served
source fetch, its RAM transactions, TLB and instruction cache. Any two
coherent served base fetches agree on their complete source fetch
result, even when their bus transactions differ.

The raw data-trap input now accepts the generated observation and a
route policy for the resulting source fetch. It derives the covered
paged LOAD, ordinary STORE and Bare aligned LOAD framed rounds without
a caller-supplied source fetch witness. The same input is admitted to
the exact labelled RAM replay and to the broad mixed reset replay
that also covers waiting rounds.

The preceding serial project build passed at 1391 proof sources.
The new leaves passed their checks and the proof roster has 1395
source files.

### Q680, Q682 and Q685. Source-selected interrupt replay and unique labels

The actual pending-interrupt round now derives the generated handler
from the selected source interrupt. It checks the asynchronous trap
label, empty bus trace, clocked execution, board controls and final
physical memory. It accepts a matching actual interrupt observation
in place of an explicit initially active source hart.

The mixed reset theorem admits source-selected pending interrupts
alongside WFI idle and wake, the raw data-trap inputs and the existing
mixed instruction rounds. At the exact RAM schedule level, any two
replays of the same Sail input and boundary sequences with the same
initial physical memory agree round by round on their architectural
outcome labels.

The preceding serial project build passed at 1395 sources. A focused
audit closed coherent base fetch result uniqueness under the global
context. The new leaves passed their checks and the proof roster has
1398 source files.

### Q684, Q686–Q689 and Q691–Q693. Observed interrupts, fetch faults and instruction bits

The actual asynchronous observation alone determines the selected
source interrupt, its cause and the zero trap address. The mixed
reset replay can use this observation in place of a supplied source
interrupt selection.

For an active step with no dispatched interrupt, the generated fetch
agrees with the typed step record. It yields the exact fault context
for a fetch failure, and the instruction bit pattern and width for a
base or compressed execution. The existing base trap statement is
preserved as a corollary. A reached noncompressed retirement now
recovers its served source fetch from the actual typed retirement.
A reached compressed execution trap likewise recovers the 16-bit
source instruction, served RAM transactions, TLB and instruction cache.

The observed fetch-failure input supplies the actual typed step and
derives a full source-labelled and clocked fetch-fault round and next
exact fetch boundary. The Bare misaligned PMA denial now derives the
entry, profile and absent-interrupt conditions from a served fetch
match and reached actual trap. It returns the checked source and
clocked round with the next exact fetch boundary.

The preceding serial project build passed at 1398 proof sources.
The upgraded active-fetch cone and new leaves passed their checks.
The proof roster has 1404 source files.

### Q690. Preserve control registers through an observed fetch fault

The clocked fetch-fault finalizer now exposes its proof of full board
control preservation. The reachable, actual-macro, schedule-matcher
and observed-fetch entry points carry this result through the generated
fault handler and clock boundary. The original public statements remain
available as projections with the same premises and conclusions.

The 1404-source project build passed after rebuilding 221 affected
modules. The source roster is unchanged.

### Q694, Q697, Q699–Q701 and Q709/Q714 helpers. Observed retirements and compressed memory setup

The bare misaligned LOAD PMA trap now preserves full board controls
through the actual generated fault and exception postlude. Its raw
input recovers the served source fetch from the typed observation
and admits the exact framed round without a source fetch witness.

Raw compatible RAM retirement now uses the actual typed retirement
to derive its served base fetch. The routed LOAD and STORE conditions
and byte-cache policy remain explicit. The exact labelled reset
schedule composes this retirement input with the observed raw data
traps and previously covered exact RAM rounds. The generic retirement
fetch bridge also recovers the actual source result for compressed
retirements.

The compressed redirect inversion recovers the actual redirected
execute run, its two-byte next-PC setup, and the typed execution
information. The symbolic C.LD and C.SD decoder proof checks source
decode, generated decode and the base instruction produced by ExecuteAs.
The source retirement and LOAD board finalizer helpers now also accept
the served instruction length. The complete compressed memory rounds
are separate from these checked setting and finalization pieces.

All new leaves passed against the preceding 1404-source rebuild.
The proof roster has 1414 source files.

### Q696, Q702 and Q706 providers. Active-step fetch classification and controls

The generated active-step inversion with no dispatched interrupt now
classifies the fetch failure, external fetch failure and execute
constructors. Execute observations carry either the exact 32-bit
instruction or the zero-extended compressed halfword. The earlier
instruction-bits and fetch-origin statements remain projections.

The existing WFI entry and served timer LOAD finalizers expose their
full board-control preservation proofs. The timer result retains
the existing exact MMIO trace for the supported M-mode W8 read.
The legacy WFI and timer theorem signatures are preserved.

The project build passed at 1414 proof sources after rebuilding
25 affected modules.

### Q696, Q703–Q704, Q706–Q712 and Q714–Q715. Automatic board prefix and observed instructions

The reached active macro with no source interrupt either reports a
fetch failure or executes an instruction. The reset matcher handles
WFI idle/wake, pending interrupts and fetch faults from the exact board
state and actual generated step. Only the remaining executed instruction
takes an active coverage policy. The input specifies one clock tick by
its pointwise behavior.

The mixed reset specialization recognizes a typed standard WFI entry
automatically and preserves machine/supervisor mode, the wait state,
memory and full board controls. It also admits the exact RAM observation
matcher and retired timer LOAD rounds. The latter recover the actual
base fetch and serve the typed W8 mtime or mtimecmp read under the
existing M-mode PMP and pointer-masking conditions.

For compressed memory operations, the checked C.LD and C.SD active
reflections preserve the two-byte source fetch and generated execution.
The aligned routed C.LD case now has a complete source-labelled
retirement with the actual clocked board endpoint and control frame
from its paired fetch. The observed retirement also recovers this
paired two-byte fetch from the actual typed C.LD record. Coherent
served compressed fetches agree on their complete source result,
including TLB and instruction cache.

The Bare misaligned PMP control theorem retains the first denied
physical byte as the reported source fault address and returns the
served read-prefix evidence and full control frame.

The preceding 1414-source full build passed. The new leaves passed
their canonical checks. The proof roster has 1425 sources.

### Q719. Expose full control preservation through the illegal-instruction finalizer

The generic matched-fetch illegal-instruction theorem now returns the
full control frame from its checked generated handler and clocked
postlude. The original theorem remains a projection with the same
statement. Both the compressed illegal and observed User-WFI routes
can use the same stronger finalizer.

The project build passed at 1425 proof sources after rebuilding
22 affected modules. The source roster is unchanged.

### Q713, Q716 and Q722–Q729. Automatic WFI outcomes and labelled compressed RAM schedules

The generic controls result lets the actual typed User-WFI illegal
trap preserve the exact board and machine pointer-masking boundary.
The mixed reset matcher now automatically handles either typed WFI
entry or typed illegal WFI with the WFI instruction bits. The observed
compressed illegal instruction also supplies a framed trap round
when the source and generated decoders both classify it as illegal.

Aligned C.SD now has a full checked two-byte retirement. The proof
retains the write-buffer drain, changed physical RAM, instruction-cache
compatibility and clocked board endpoint. The actual retirement recovers
the served compressed fetch without a caller-supplied fetch witness.
The exact labelled RAM reset schedule interleaves these C.SD and C.LD
rounds with the earlier raw retirements and traps. The broad reset
matcher admits the same compressed memory rounds and framed compressed
illegal cases alongside automatic WFI outcomes.

The reached Bare misaligned PMP LOAD has a labelled and clocked macro
and an exact next boundary. Its trap address is the first denied byte
and its data-phase evidence retains the served prefix.

The preceding 1425-source project build passed. The new leaves
passed their checks. The proof roster has 1435 sources.

### Q720 and Q730. Reached LOAD exceptions

The Bare misaligned PMP LOAD trap now recovers its served fetch from
the observed base instruction. Its framed label keeps the full fetch
and data bus prefix through the first physical byte denied by PMP.

The aligned compressed C.LD translation trap preserves the two-byte
instruction, exact source page-table walk and trap address, RAM and
fetch-installed TLB and instruction cache. It uses a paired compressed
fetch and retains post-translation physical read faults as a separate
case.

The 1435-source build passed. These three added modules passed
individual checks and bring the roster to 1438 proof sources.

### Q731–Q744 and Q748. Observed ALU, timer writes and mixed replays

The Bare misaligned PMP LOAD trap now recovers the served fetch from
the observed base instruction. The exact labelled RAM reset schedule
includes this first-denied-byte trap along with the earlier raw and
compressed RAM outcomes.

An observed M-mode aligned W8 STORE to mtimecmp[0] recovers the actual
base fetch and labels the single timer write. The proof gives the new
compare value, one clock tick, unchanged RAM and the complete control
frame. The mixed replay now accepts these writes alongside the checked
aligned mtime and mtimecmp[0] reads.

The six checked base ALU constructor families now obtain their served
fetch and absent interrupt from typed instruction retirement. Their
labels carry the fetch bus transactions, and the clocked endpoint
preserves physical RAM, instruction-cache compatibility and board
controls. The mixed reset theorem admits these retirements alongside
the earlier WFI, interrupt, compressed RAM, PMP trap and timer cases.

The C.LD translation-trap matcher recovers the actual two-byte fetch
from its typed generated trap. A served source translation fault
selects this case and excludes the physical read alternative. The
tagged round carries the fetch and page-table transactions, leaves RAM
unchanged and keeps the clocked exact next boundary. Separately, the
symbolic C.LW and C.SW field decoders agree on compact registers and
byte offsets, and Sail redirects them to signed W4 LOAD and W4 STORE.
The active C.LW proof identifies the sign-extended register value and
keeps the two-byte fetch; it also exposes physical and translation
errors separately from the demonstrated retirement.

A computed base ALU classifier recognizes exactly the checked opcode
encodings and supplies the instruction and destination directly from
the observed raw bits. Its soundness and completeness are closed
under the global context. The RAM matcher uses this computation for
typed base retirement admission.

The 40-module provider rebuild passed before the new leaves were
registered. The proof roster has
1450
sources after these additions.

### Q737, Q739–Q740 and Q745–Q761 and Q763–Q764. Observed integer control and compressed word memory

Actual typed retirement now drives exact RAM labels for covered
compressed ALU, integer multiply and divide, LUI/AUIPC, all six base
conditional branches, JAL/JALR and the selected compressed redirects
and zero branches. The jump and branch rounds retain the actual
source and generated PC. Jump writeback includes the architectural
zero-register behavior. Each admitted round retains the fetch
transactions, clocked board endpoint and control frame. The observed
FENCE.RW and FENCE.TSO cases keep the fetched cache, while FENCE.I
clears it, under the checked encodings.

Aligned signed C.LW and C.SW recover the served two-byte fetch from the
actual retirement. The C.LW proof identifies the sign-extended value.
C.SW carries the W4 data bytes, exact write-buffer drain and changed
physical RAM with the byte-compatibility policy. The C.LW translation
trap keeps physical RAM unchanged, preserves the fetch-installed
TLB and instruction cache, and labels the served page-table walk.

The exact labelled RAM replay interleaves these integer and compressed
rounds with the earlier raw retirement and trap cases. The unified
observed reset matcher also derives waiting, interrupt and fetch-fault
outcomes before it needs instruction coverage, and includes the
previously checked timer I/O and WFI instruction cases. Projecting
each source label to its architectural outcome gives exactly the
generated Sail sequence for the same boundaries. A timer compare
write followed by the board tick determines the next MTIP bit. When
enabled, nondelegated and ahead of all pending higher-priority
interrupts, it selects a machine-timer interrupt.

The 1450-source build passed. The proof roster has 1476 sources after these additions.

The 1476-source project build passed after rebuilding the six
control-preserving providers and their dependent proof modules.

### Q762, Q766, Q768–Q777. RAM and routed timer labels in one reset replay

The exact data schedule carries a source macro observation at each
Sail boundary. Timer rounds also carry the singleton routed CLINT
transaction and the corresponding device effect. Architectural
outcomes project directly to the generated Sail sequence, and the
source schedule lifts to the relaxed board.

WFI idle and wake, selected asynchronous interrupts and fetch faults
now get exact source labels before instruction coverage is consulted.
The same labelled reset replay admits typed WFI entry and User-mode
WFI illegal traps. The observed C.SD and C.SW translation traps recover
the two-byte fetch, identify the served translation trace, and retain
unchanged RAM and the fetch-installed TLB and instruction cache.

The selected SFENCE.VMA round obtains its served fetch from the
actual retirement and carries the filtered TLB, its direct-cache
relation and the preserved instruction cache. Machine mscratch reads
with zero source and CSRRW mscratch also recover the actual fetch
and give exact source labels and clocked endpoints. The write case
records the previous value returned to the register and the newly
written mscratch value.

The 1476-source project build passed. The proof roster has 1494 sources after these additions.

The 1494-source project build passed after rebuilding 53 proof modules.

### Q778–Q800. Labelled atomics, return, breakpoint and FCLASS

Typed LR, SC and AMO retirement recover their served 32-bit fetch from
the actual generated observation. The recorded source transactions
include the translation walk and the atomic action. LR installs the
selected reservation; SC clears it and records the RAM result for
either reservation decision. AMO records the old word and exact
read-modify-write result. A successful SC or AMO requires the resulting
RAM bytes to agree with the retained instruction cache.

The reset matcher also admits the checked MRET and SRET return
profiles, the typed illegal cases and compressed EBREAK with its
actual two-byte fetch and breakpoint address. FCLASS.S and FCLASS.D
use a computed width classifier and preserve the generated floating
registers and FCSR while writing the integer classification result.
The symbolic quadrant-10 C.LWSP, C.SWSP, C.LDSP and C.SDSP proofs
establish their x2 base register, register fields, byte offsets and
Sail redirection.

The 1494-source project build passed. The proof roster has 1509 sources after these additions.

The 1509-source project build passed after rebuilding 67 proof modules.

### Q767, Q780, Q790, Q801–Q814. Observed outcomes and labelled reset replay

For actual aligned LR, SC and AMO retirements, the served fetch and the
source translation and protection route follow from the observed
retirement. A candidate translation or access fault would generate
a different macro outcome. SC keeps the post-write cache condition
for a reservation hit, and AMO retains the cache condition for every write.
The aligned LR endpoint still reports the
reservation and exact load transaction.

FEQ, FLT and FLE in both floating-point widths recover the served
fetch and carry the integer result, accrued flags, and FCSR relation.
Their raw classifier determines both width and comparison operation.
The SailFloatOps specialization supplies backend compatibility by
reflexivity. MRET and SRET share a typed input that derives the
permission branch from the reached boundary. The illegal SFENCE.VMA
round needs no virtual-address geometry guard. The separate x0,x0
decoder certificate computes its all-MISA-read trace.

Stack-relative C.LWSP, C.LDSP, C.SWSP and C.SDSP have typed aligned
RAM retirement endpoints with two-byte PC advance, exact data TLB,
and labelled data transactions. The STORE rounds record the drain
and require cache-compatible writes. LOAD translation traps retain
the fetch-installed TLB and leave RAM unchanged. The C.LD PMP fault
instead retains the successful data translation's TLB and records
the access-fault label and the exact virtual address.

The combined replay threads these rounds through the existing
before-instruction and routed timer cases. Its observations project
to the generated Sail outcome sequence and the source path lifts to
the relaxed board.

The 1509-source project build passed. The proof roster has 1539 sources after these additions.

The 1539-source project build passed after rebuilding 80 proof modules.

### Q767, Q818–Q833. Typed retirement and extended device outcomes

Actual LR, SC and AMO retirement now determines virtual address
alignment. The active Sail body for the served instruction is
compared with the generated misalignment trap by execution
determinism. The exact labelled matchers no longer take an
alignment witness. The write-side cache conditions still apply
to the SC hit and AMO write.

The full-width Bare mtime store matches the generated CLINT write,
the routed source transaction, and the next tick. The machine
timer compare register remains unchanged and mtime advances from
the newly written value. This transaction has an exact timer
effect and can be interleaved with existing labelled RAM and CLINT
rounds. The reset replay projects the resulting observations to the
generated Sail outcomes and lifts the source path to the relaxed
board.

The floating-point raw classifiers cover FMV.W.X, FMV.D.X,
FMV.X.W, FMV.X.D and both widths of the three sign-injection
operations. The writeback proofs recover the served 32-bit fetch
from actual Sail retirement and retain the board boundary and
floating-point register and FCSR agreement.

The new label cases include base ECALL and EBREAK, machine CSRRW
mseccfg illegal execution, and paged physical protection traps
for C.LW, C.LD, C.LWSP and C.LDSP. In the compressed LOAD cases the
actual physical error determines PMA denial or a PMP rejection for a
contained RAM access. The endpoint records the exact virtual
address, the retained data TLB, and unchanged RAM.

Machine CSRRS and CSRRC on mscratch share the checked-fetch
retirement path. The endpoint carries the old value returned to rd,
the post-instruction mscratch value, and the zero-source read-only
behavior with the other board state preserved.

The 1539-source project build passed. The proof roster has 1560 sources after these additions.

The 1560-source project build passed after rebuilding 95 proof modules.

### Q849. Bare compressed LOAD outcomes and machine cause CSR writes

The shared aligned Bare protection theorem covers C.LW, C.LD,
C.LWSP and C.LDSP under the source protection-denial route. The
raw input uses the successful source LOAD decode to recover the
compressed fields. The actual generated trap records the faulting
virtual address and exact fetch label, and retains the fetch TLB,
instruction cache and RAM.

The corresponding successful compressed RAM theorem selects the
aligned, singleton misaligned or split path using the served
instruction and data geometry. Signed word and doubleword loads
advance the PC by two and write the observed value, with exact
source transactions and final data TLB. The split case carries the
existing low and high fragment RAM premises tied to the recovered
fetch. The matched clocked and raw labelled entry points share
this execution proof.

Machine CSRRW to mcause and scause recovers its decoder from the
raw CSR address and instruction fields, for all source and
destination register choices. Its actual retirement records the
legalized cause value, integer writeback, PC, clock and framed
board state. The new reset replay combines these cases with the
previous labels and routed timer effects.

The 1560-source project build passed. The proof roster has 1570 sources after these additions.

The 1570-source project build passed after rebuilding 4 proof modules.

### Q852. Machine cause CSR zero-source reads

The exact labelled memory and CSR replay now also admits machine-mode
CSRRS and CSRRC with x0 as the source, and CSRRSI and CSRRCI with a zero
immediate. Both mcause and scause are covered for every destination
register. The proofs recover the typed instruction and exact address
from the actual fetched word, write the old CSR value to the destination
under the x0 rule, and preserve the selected cause CSR across retirement.

The 1570-source project build passed. The proof roster has 1572 sources after these additions.

The 1572-source project build passed after rebuilding 3 proof modules.

### Q855. Computed compressed translation faults and base software trap labels

The compressed integer LOAD trap replay recovers the actual raw fetch
and derives singleton misaligned geometry from the effective address.
Its source translation and generated address run yield the same trap
label, exact served bus prefix and fetch-updated TLB and ICache.

For 32-bit ECALL and EBREAK, the actual typed trap and exact raw word
are sufficient to derive the standard cause and trap value. The
canonical execution and the observed execution have the same Sail
trace, and uniqueness of the observed outcome identifies both trap
fields before the exact source replay.

For machine CSRRWI, the exact raw decoder covers both cause addresses,
all 32 immediate values and all 32 destination registers. Register and
immediate writes share the checked-fetch execution and CSR legalization
proofs. In particular CSRRWI with a zero immediate writes zero to the
selected cause CSR in the actual final state.

The 1572-source project build passed. The proof roster has 1578 sources after these additions.

The 1578-source project build passed after rebuilding 7 proof modules.

### Q857. Actual compressed LOAD high-fragment translation traps

For the four compressed integer LOAD forms, the generated address phase
now recovers the first successful translation and the upper-fragment
translation failure from the actual typed trap run. The matching label
contains the instruction fetch, the low fragment page-table traffic and
RAM reads, then the faulting high fragment walk. The exception records
the high virtual address and the source trap preserves the TLB updated
by the low translation. The generic address-phase proof relates the
actual generated error without a prescribed fragment count.

The 1578-source project build passed. The proof roster has 1582 sources after these additions.

The 1582-source project build passed after rebuilding 1 proof modules.

### Q861. Clocked MSIP[0] writes with exact board labels

The actual retired aligned Bare SD to CLINT MSIP[0] now has a generated
store, a source route and an exact singleton device projection. The
endpoint writes bit zero of the source register into MSIP[0] and advances
mtime by one. The next derived MSIP input is the written bit combined
with the existing external software-interrupt input. The machine
software interrupt selection lemma applies when the global and MSIP
enables are set, the MSIP and MEIP delegation bits are clear, and MEIP
is clear in the enabled pending set.

The aligned Bare device-store phases are shared across W1/W2/W4/W8.
The clocked CLINT execution shares the fetched instruction, register
frame and postlude proofs across widths. The existing W8 mtime and
mtimecmp statements are retained as instances. The exact labelled reset
replay now combines MSIP writes with the earlier timer and RAM/CSR
observations.

The 1582-source project build passed. The proof roster has 1593 sources after these additions.

The 1593-source project build passed after rebuilding 82 proof modules.

### Q865. Actual compressed LOAD low-fragment translation traps

The split-load replay also covers a fault in the first translation of a
compressed integer LOAD. The exception records the initial virtual
address, the source trap retains the TLB from instruction fetch, and
its exact label adds only the first faulting page-table walk to the
fetch transactions.

The 1593-source project build passed. The proof roster has 1596 sources after these additions.

The 1596-source project build passed after rebuilding 1 proof modules.

### Q871. Exact clocked CLINT SW outcomes

The actual retired aligned Bare SW to CLINT mtime or mtimecmp selects
the low or high half using the routed physical address and preserves the
other half at the write. Retirement advances mtime by one after the
write. The next MTIP input compares unsigned mtime with the updated
mtimecmp. The same instruction width now also writes MSIP[0]. Its
effect is bit zero of the truncated source register value.

The two SW instruction paths share the proof that the generated
truncated register value agrees with the little-endian source bus word.
Both retain the exact labelled RAM/CSR/CLINT replay from reset and
supply a singleton projected device transaction.

Rocq reported the register-half preservation, next MSIP input and
machine software interrupt selection lemmas closed under the global
context.

The 1596-source project build passed. The proof roster has 1606 sources after these additions.

The 1606-source project build passed after rebuilding 18 proof modules.

### Q872. Select a compressed LOAD page-fault phase from the full source trace

The split compressed LOAD replay now accepts a whole served source page
fault and its RAM bus trace. The theorem recovers the first failing
translation from this run. A high-fragment fault additionally recovers
the low fragment's successful RAM reads and their physical range from
the served bus steps. The actual typed Sail trap then determines the
same fault address, bus order and final TLB.

The 1606-source project build passed. The proof roster has 1609 sources after these additions.

The 1609-source project build passed after rebuilding 1 proof modules.

### Q873. Bare compressed STORE protection traps and machine cause CSR set/clear

C.SW, C.SD, C.SWSP and C.SDSP share the raw decoder and STORE redirect.
An aligned Bare PMP or PMA failure now matches the actual generated
retirement trap. The exact label contains the fetch transactions, and
the boundary preserves the fetch-updated TLB and ICache and the RAM
contents.

Machine CSRRS, CSRRC, CSRRSI and CSRRCI with nonzero source fields now
update mcause and scause through the same OR or AND-NOT and WARL
proof. The register-source value may be zero. The actual generated
decoder certificate covers destination x0 and x1. The source and
generated runs agree on the legal cause value, old-value writeback,
retirement, clock and framed board state.

The 1609-source project build passed. The proof roster has 1619 sources after these additions.

The 1619-source project build passed after rebuilding 16 proof modules.

### Q876. Recover the compressed split LOAD source page fault from Sail

The actual typed compressed LOAD page fault now determines the source
fault execution and its exact served data transactions. The guard
supplies the split geometry and RAM or PMA policy for successful
translations. The actual generated translation or physical error phase
is reflected into the source. Lower and upper translation failures keep
their corresponding TLB states. The reflected physical access-fault
outcome has a different exception code and is excluded by the actual
page-fault observation.

For aligned Bare compressed STORE, the empty-bus source access fault
determines a protection denial and preserves the input buffer and TLB.
The exact labelled replay accepts that served source result in place of
an explicit PMP or PMA failure condition.

The 1619-source project build passed. The proof roster has 1624 sources after these additions.

The 1624-source project build passed after rebuilding 3 proof modules.

### Q880. Compressed STORE translation and split LOAD access faults

The four compressed STORE forms share a translation-fault replay over a
single virtual range. The path uses the actual generated fault and
records the source page-table walk after the fetch transactions. It
keeps the fetch-updated TLB and ICache and preserves RAM.

Actual split compressed LOAD replay now covers access faults as well as
page faults. With the stated RAM or PMA policy, it reconstructs the
source failure, address, served transaction order and final TLB from the
actual execution. The fault may occur in either fragment, at address
translation or after a successful translation. The earlier page-fault
admission remains available through the more general matcher.

The 1624-source project build passed. The proof roster has 1631 sources after these additions.

The 1631-source project build passed after rebuilding 4 proof modules.

### Q881. First-fragment translation traps of split compressed STOREs

The four compressed STORE forms now recover the computed page split
and match the actual generated fault in the first translation. The
label comprises the instruction fetch and the first faulting table
walk. The next boundary keeps the TLB from fetch and preserves RAM and
the ICache.

The 1631-source project build passed. The proof roster has 1634 sources after these additions.

The 1634-source project build passed after rebuilding 4 proof modules.

### Q883. Symbolic generated CSR decoder and arbitrary cause destinations

The generated CSR decoder is checked for any 12-bit CSR address and
any 5-bit source and destination fields across the six register and
immediate encodings. The proof uses symbolic opcode and function
fields, and checks the preceding generated decoder candidates in
separate certificates before identifying the selected arm.

Machine cause CSRRS, CSRRC, CSRRSI and CSRRCI with nonzero source fields
now replay for every destination register. The existing x0/x1 entry
points are corollaries of this arbitrary-destination result. The exact
labelled reset replay uses the enlarged input.

The 1634-source project build passed. The proof roster has 1643 sources after these additions.

The 1643-source project build passed after rebuilding 11 proof modules.

### Q885. Compute the paged compressed LOAD fault route

For the four compressed integer LOAD forms, the paged matcher computes
whether the observed effective address uses one virtual range or two.
The single-range proof covers naturally aligned and misaligned accesses.
It derives the actual page-table or physical protection fault, source
transactions and final TLB under the RAM or PMA policy. A split access
uses the existing low and high fragment proof. The combined admission
needs the actual typed trap and the computed route policy.

The 1643-source project build passed. The proof roster has 1649 sources after these additions.

The 1649-source project build passed after rebuilding 1 proof modules.

### Q887. Actual writes to mtval and stval

Machine CSRRW and CSRRWI now replay for mtval and stval for every
destination register and all register sources or immediate fields.
The checked execution returns the old CSR value to the destination and
stores all 64 bits of the register source or the zero-extended immediate.
A zero immediate writes zero. The trace and boundary include the exact
fetch label, clock and framed board state.

The shared clocked CSR round covers the two cause CSRs and the two
trap-value CSRs. The existing public cause statements use the same
round through projections.

The 1649-source project build passed. The proof roster has 1653 sources after these additions.

The 1653-source project build passed after rebuilding 13 proof modules.

### Q888. Actual C.NOP and C.ADDI x0 hint retirement

A typed compressed successful retirement with quadrant 1, funct3 000
and destination x0 now yields the exact labelled source retirement.
The same proof handles canonical C.NOP and the C.ADDI x0 encodings
with nonzero immediates. It recovers the fetch from the actual
observation, retains the exact fetch transactions and advances the PC
by two along with the board clock.

The 1653-source project build passed. The proof roster has 1654 sources after these additions.

The 1654-source project build passed after rebuilding 1 proof modules.

### Q889. Actual Bare compressed LOAD protection faults

The four compressed integer LOAD forms now recover an actual Bare
physical protection fault at either natural alignment or a misaligned
address. The guard states that PMA denies the request or the requested
span is in board RAM. The proof derives the PMA decision or the first
PMP-denied chunk from the actual generated fault. It records any served
reads before the denial and preserves RAM and the fetch-updated TLB.
The earlier paged matcher retains its statement through the common
clocked trap completion.

For a split compressed STORE with a successful low RAM fragment, the
high translation fault now retains the bytes written by the low
fragment and its installed TLB entries. Its source label orders the
fetch, low table walk, byte drains and high faulting walk. The cache
coherence premise excludes overlap between the low write and the
bytes held in the ICache after fetch.

The 1654-source project build passed. The proof roster has 1661 sources after these additions.

The 1661-source project build passed after rebuilding 10 proof modules.

### Q890. Trap-value set/clear and unified actual compressed LOAD fault replay

- Exact machine-mode replay now covers mtval and stval CSRRS, CSRRC, CSRRSI
  and CSRRCI with arbitrary destination and source fields. A zero source
  field leaves the CSR unchanged. A nonzero source field writes the full
  XLEN OR or AND-NOT value and returns the old CSR value to the destination
  under normal x0 semantics.
- The unified compressed LOAD entry selects Bare or paged data translation
  from the related hart, then uses the actual decoded address and width to
  select the singleton or split route. Its admission accepts both existing
  Bare and paged actual inputs. The labelled reset replay includes both
  additions.

The 1661-source project build passed. The proof roster has 1666 sources after these additions.

The 1666-source project build passed after rebuilding 16 proof modules.

### Q891. Exact exception-PC writes

- Machine-mode CSRRW and CSRRWI on mepc and sepc now replay from reset for
  every source and destination field. The old exception PC is read under
  the alignment invariant of reachable harts. The write saves the XLEN
  result of legalize_epc, which clears bit zero.

The 1666-source project build passed. The proof roster has 1669 sources after these additions.

The 1669-source project build passed after rebuilding 19 proof modules.

### Q892. Exception-PC set and clear and split compressed STORE page faults

- Exact machine-mode mepc and sepc replay covers CSRRS, CSRRC, CSRRSI
  and CSRRCI with arbitrary destination and source fields. A zero source
  field reads without updating the CSR. Otherwise the board applies
  legalize_epc to the XLEN OR or AND-NOT result before storing it. The
  old aligned value is returned according to x0 semantics.
- A single compressed STORE page-fault input accepts the complete served
  source STORE. It derives the failing fragment from that execution and
  matches the actual typed Sail trap. A low-fragment fault has no data
  writes. A high-fragment fault preserves the low-fragment RAM writes
  and TLB and checks disjointness with the post-fetch ICache.

The 1669-source project build passed. The proof roster has 1675 sources after these additions.

The 1675-source project build passed after rebuilding 5 proof modules.

### Q893. Derive split compressed STORE page faults from the actual typed run

- The reset schedule can use the generated compressed STORE run directly.
  The proof connects the generated ExecuteAs body to the reflected
  virtual write and derives the complete served source STORE and its
  fault address. The RAM/PMA route hypotheses exclude unmodelled device
  fragments, and the post-fetch ICache condition covers low-fragment
  writes. The caller does not provide a source STORE run or select
  which fragment faults.

### Q894. Actual compressed STORE page faults over one virtual range

- A generated compressed STORE whose virtual range is a singleton now
  derives the failing translation from the typed Sail execution. The
  guarded route accepts physical fragments in board RAM or with PMA
  denied. Both singleton and split page faults use the same generated
  STORE inversion and checked post-fetch state.

The 1675-source project build passed. The proof roster has 1680 sources after these additions.

The 1680-source project build passed after rebuilding 4 proof modules.

### Q895. Scratch CSR operations and compressed CLINT timer reads

- Exact machine-mode mscratch and sscratch replay covers CSRRW, CSRRWI,
  CSRRS, CSRRC, CSRRSI and CSRRCI with every source field and destination.
  The common proof tracks full-width CSR values, the instruction-specific
  zero-source write rule and old-value writeback.
- The device replay accepts actual C.LD and C.LDSP reads of CLINT mtime
  and mtimecmp[0] in machine-mode Bare with PMP permission. It records
  the returned 64-bit value in the single device-read transaction before
  the tick, writes back under normal x0 semantics, and advances the PC by
  two. The labelled reset schedule accepts these steps alongside the
  previous CLINT and RAM/CSR inputs.

The 1680-source project build passed. The proof roster has 1694 sources after these additions.

The 1694-source project build passed after rebuilding 30 proof modules.

### Q896-Q901. Continuation checkpoint

- Q896 checks the actual compressed STORE page-fault matcher which
  computes the singleton or split route. Both prior admission predicates
  imply the computed-route admission.
- Q897 checks the C.SD/C.SDSP clocked round and actual retirement for
  writes to mtime and mtimecmp[0]. The device-outcome adapter
  `ScalarAccessBoardExactPmaCompressedTimerStoreOutcome.v` still needs the
  existing timer-outcome dependencies rebuilt and the adapter checked.
- Q898/Q899 check the actual machine mtvec/stvec CSR write, set and clear
  matchers, including the register and immediate forms. Q900 checks
  machine mhartid reads by the four zero-source forms for every rd.
- Q901 checks the Bare misaligned STORE virtual-write reflection. Clocked compressed STORE replay is pending.

The roster now has 1707 sources. The new Q896 and Q898-Q900
branches are present in `ScalarAccessBoardExactPmaLabelledMemoryCsrReplay.v`.
The targeted modules passed; the edited labelled reset dispatcher and
full project still need a serial rebuild. The previous fully checked
roster recorded above has 1694 sources.


### Q902-Q912. Actual CLINT, STORE fault and CSR replay

The clocked compressed CLINT write and W4 read rounds and their device
outcome adapters passed. The labelled input includes C.SD/C.SDSP and
C.SW/C.SWSP timer and MSIP[0] writes, and C.LW/C.LWSP reads of MSIP[0]
or either 32-bit half of mtime and mtimecmp[0].

The compressed STORE matcher computes singleton versus split routing
from the actual fetched encoding and effective address. The singleton
and split data reflectors recover the exact cause, trap address, served
traffic and TLB. A high-fragment fault retains the bytes committed by the
lower RAM fragment, under the post-fetch ICache range condition.

Machine marchid, mvendorid, mimpid and mconfigptr reads have checked
actual matchers with value guards against the source configuration.
Machine medeleg, mideleg and mie reads use the existing machine CSR
relation. The mideleg write witness checks that writing 0x2000 breaks
the machine CSR relation under the current extension configuration.

The roster has 1742 sources. Targeted checks passed for the new modules.
The combined labelled dispatcher and the 1742-source serial proof
roster build both passed. The build log is
`/tmp/opencode/resume-targeted/final-build.log`.


### Q913-Q915. Checked continuation after the labelled rebuild

The 1748-source proof roster passed the serial incremental build.
The source and Sail mideleg write masks agree exactly when input bit 13
is clear. The generalized generated write result is value AND 0x222
in the checked extension profile. All four machine information register
value guards hold at exact board reset and carry through a macro whose
event trace frames those registers.

Actual W8 MSIP reads through C.LD and C.LDSP have checked CLINT routing,
clocked retirement and device outcomes. The earlier W8 timer load
interfaces remain available through wrappers. Successful misaligned
compressed STORE now has a checked data reflector, clocked retirement
proof and raw schedule matcher. The matcher computes singleton or split
geometry and preserves RAM and post-fetch ICache coherence according to
its range policy. Both admissions are wired into the labelled reset
dispatcher. The 1749-source serial incremental build passed.
The build log is `/tmp/opencode/resume-targeted/extended-roster.log`.


### Q916-Q921. Delegation CSR writes and typed base RAM retirement

Machine medeleg now has exact clocked retirement and labelled reset
replay for the register and immediate write, set and clear operations.
The masks and old-value writeback agree, including the zero-source
set/clear rule.

Machine mideleg has the same six forms under the exact mask agreement
condition. An effective write requires bit 13 clear. A zero-source
set/clear leaves the CSR unchanged. CSRRWI discharges the condition
from the five-bit immediate width.

The base LOAD/STORE matcher derives the exact fetch from actual typed
retirement. Its admission supplies the successful RAM route and the
STORE ICache compatibility condition. It preserves the exact ordering
of fetch and data transactions and covers all supported base widths.

The four machine-information reset guards now carry through explicit
Sail macro schedules whose traces frame the corresponding registers.

The targeted matchers and labelled memory/CSR dispatcher passed in
/tmp/opencode/codex-q916/dispatcher1.log.

The 1767-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/verified-roster.log`.


### Q922-Q924. Machine interrupt enables and typed base memory faults

The source mie mask is invariant from reset. Direct mie writes mask the
input. SIE writes use a submask and preserve zeros outside the supported
bits. Other source steps frame mie. Under this invariant generated Sail
writes produce the same value as the source for CSRRW, CSRRWI, CSRRS,
CSRRC, CSRRSI and CSRRCI. The actual observation matchers derive the
old-value constraint from board reachability.

Typed base paged LOAD and ordinary STORE traps and Bare LOAD traps now
also replay through the labelled RAM outcome dispatcher. The admitted
Bare misaligned routes retain the PMA or first denied PMP chunk guard.

The 1777-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full5.log`.


### Q925-Q928. CLINT reads and supervisor interrupt-enable CSRs

Actual base LD supports the exact device reads of MSIP[0], mtime and
mtimecmp[0]. The LW and LWU matcher covers MSIP[0] and both 32-bit
halves of each timer register. It preserves signed or unsigned
writeback, the device transaction before the tick and the exact
labelled reset boundary.

Machine SIE reads now replay for the zero-source register and immediate
forms using the reset-reachable mie mask. Under the same invariant
Sail SIE write legalization matches the source masked update. The
generated write stores the full mie value and returns the projected
SIE value.

The 1789-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full10.log`.


### Q929-Q931. Exact SIE writes and narrow CLINT device faults

Machine SIE write, set and clear now replay through the labelled reset
schedule for all register and immediate source fields. The clocked
proof distinguishes the old SIE projection written back to rd from
the complete mie value stored by the instruction. A zero source
field for set or clear preserves mie.

The byte and halfword CLINT data-stage bridge pairs generated MMIO
rejection with source ExcLoadAccessFault and the exact served
BusFault transaction. The end-to-end typed trap composition is
a continuation.

The 1797-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full11.log`.


### Q932-Q935. Configured MISA, MSTATUS reads and CLINT access faults

Machine MISA CSR operations replay with the fixed configured value.
The generated write event is retained. The proof frames register
lookups pointwise through the update and recovers the exact retired
writeback through the ordinary CSR round.

Machine MSTATUS reads replay through the four zero-source encodings.
Source reset reachability derives SDT clear and SD synchronized.

Actual LB, LBU, LH and LHU at the five supported CLINT register
addresses now replay their rejected narrow-width reads. The exact
device outcome contains the served BusFault, the load access fault
at the decoded address, and the clocked trap boundary. Successful
device operations still carry their checked retirement outcomes.

The 1809-source serial proof roster passed. Build logs:
`/tmp/opencode/codex-q916/full12.log` records the main rebuild.
`/tmp/opencode/codex-q916/full13.log` records the corrected compressed
timer store adapter and the verified labelled dispatcher.


### Q936-Q937. Supervisor status and narrow CLINT writes

Machine SSTATUS reads replay through the four zero-source encodings.
Source reset reachability supplies the fixed VS and SPELP fields and
synchronized SD. The reachable read theorem and the actual labelled
matcher both passed.

The SB and SH data-stage and checked-write phases pair Sail MMIO
rejection with source ExcStoreAccessFault and the exact device
BusFault. Full observed trap replay is the remaining write path.

The 1816-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full16.log`.

### Q938. Counter-enable CSR reads

Machine mcounteren and scounteren reads replay through the four
zero-source encodings. The exact board MISA supplies Ext_U and Ext_S
respectively. Both 32-bit values zero-extend to the architecture width.

The 1818-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full17.log`.


### Q939-Q940. Narrow CLINT store faults and SATP reads

Actual SB and SH at the five CLINT register addresses now replay the
rejected narrow-width store. The exact source trace keeps the
original BusFault transaction. The device outcome records its
normalized payload, the store access fault and the clocked trap
boundary.

Machine SATP reads now replay for the four zero-source encodings.
The generated read returns the related SATP register value.

The 1823-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full18.log`.

### Q941. Misaligned CLINT word read

The checked word read at MSIP[0] plus two splits into two halfword
requests. The device rejects the first halfword. The generated run
stops there, and the source serves exactly one BusFault transaction
with no high-fragment permission premise.

The 1824-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/verified-1824.log`.


### Q942-Q943. SATP writes and typed misaligned CLINT observation

Configured SATP legalization preserves the full ASID and PPN for
Bare and Sv39. Every other mode retains the old register value. The
source retirement and generated execution proofs cover the six
machine write, set and clear variants with the RV64-SXL and Ext_S
profile. The clocked actual-observation adapter is a continuation.

A typed misaligned LW or LWU at MSIP[0] plus two recovers the precise
original instruction bits and the LOAD access-fault address. Source
data service produces one failing halfword transaction.

The 1829-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full26.log`.

### Q944. Actual SATP write replay

The six configured machine SATP CSR operations now replay from actual
typed retirement. Source reset reachability supplies Supervisor RV64
and the S extension guard. The round frames the fetch-updated TLB and
carries the exact reset boundary through accepted Bare and Sv39 writes
and writes whose unsupported mode retains the old value.

The 1833-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full27.log`.


### Q945-Q946. Senvcfg reads and misaligned CLINT trap replay

Machine senvcfg reads recover the same value from the actual typed
Sail retirement and source execution. The source FIOM-only write
mask ensures SSE stays clear from reset, so the generated read's
SSE update preserves the register.

The concrete LW or LWU at MSIP[0] plus two now has a clocked exact
labelled reset replay. The device label contains one W2 BusFault
for the executed first halfword. No permission condition is imposed
on the unexecuted high halfword.

The 1838-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full36.log`.


### Q947-Q948. Senvcfg write bodies and the five misaligned CLINT word aliases

A reusable source invariant now carries any mask-closed senvcfg
predicate from reset. Its FIOM-only instance supplies the old-value
guard for configured source and Sail senvcfg legalization. Exact
generated writes and all six machine write, set and clear instructions
preserve the architectural relation at the instruction-body boundary.

The checked FIOM update preserves the Sv39 control projections. We also
proved that the existing full-register control frame requires
unchanged senvcfg, so a FIOM-changing write needs an update-aware
board replay contract.

At each of the five configured CLINT word addresses plus two, the
generated split word read and source checks agree on the first
halfword BusFault. The first request alone requires PMP permission.

The 1844-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full48.log`.


### Q949-Q950. Machine stimecmp reads and generalized misaligned CLINT read traps

Machine stimecmp reads cover the four zero-source register and immediate
CSR instructions, with the Ext_S check supplied by the exact board MISA.
The source and generated instruction return the related full-width value
and the actual observation supplies the matching fetched word.

The clocked LW and LWU fault replay now covers all five CLINT word aliases
plus two. The exact labelled outcome serves one W2 BusFault, requires PMP
permission only for that first halfword and preserves RAM. The original
MSIP-only interfaces remain available.

Both stimecmp modules and the three generalized CLINT modules passed their
targeted builds. The labelled replay is in the next serial build.


### Q949–Q957. Verified 1868-source serial roster

The labelled reset replay now includes the four zero-source machine
stimecmp reads, the six machine stimecmp and senvcfg write operations,
and both successful and illegal supervisor stimecmp reads. The
supervisor guard proofs cover both STCE and TM and preserve the original
instruction trap value on rejection.

Both LW/LWU and SW now replay misaligned CLINT word faults at all five
word aliases plus two. SW checks both halfword permissions at announce
time before the first halfword is rejected. Its source trace retains
the original served W2 fault and the device outcome retains the
normalized transaction. No second bus transaction is served.

Machine mcounteren and scounteren have paired bodies for all six write,
set and clear instructions. Typed fetch extraction is the next stage
toward retirement and labelled reset replay.

The 1868-source serial build exited successfully. Build log:
`/tmp/opencode/q957-full.log`.


### Q958–Q959. Exact counter-enable retirement and verified 1871-source roster

The 32-bit storage variant of the checked CSR round supports both machine
counter-enable registers. Typed actual retirement recovers the served fetch
and encoded instruction, then derives the exact source retirement and
clocked board boundary. CSRRW, CSRRWI, CSRRS, CSRRC, CSRRSI and CSRRCI
track the stored three-bit value, the old XLEN writeback, and the zero-source
set/clear rule. Both registers are now admitted by labelled reset replay.

The 1871-source serial build exited successfully. Build log:
`/tmp/opencode/q959-full.log`.


### Q960–Q961. Status and menvcfg profiles, verified 1876-source roster

Reset-reachable source mstatus has the configured fixed fields, RV64 XL
values, legal MPP, and synchronized SD. The paired actual status CSR
writes cover zero, all ones and the reserved MPP input from reset.
Arbitrary requested and prior MPP fields have a checked legalization.
A stale XS=Dirty witness outside the reset profile differs because the
source preserves XS while the generated status legalizer clears it.

Machine menvcfg has an arbitrary-value exact CSR write under the
reset-reachable FIOM/STCE-only old profile. The resulting XLEN value
is masked by 0x8000000000000001. Sv39 configuration projections and
clock-filter bits carry through the write. When STCE is disabled,
the source STIP latch agrees with the already sampled generated mip.
Full-register control equality still requires an unchanged menvcfg,
so actual retirement needs the update-aware board path.

The 1876-source serial build exited successfully. Build log:
`/tmp/opencode/q961-full.log`.


### Q962–Q963. Status lift and menvcfg bodies, verified 1878-source roster

Machine menvcfg now has the exact generated read and configured CSR
access checks. CSRRW and CSRRWI preserve the old-value writeback and
execute with the masked value. The source matched-fetch retirement
applies the STIP latch, and the companion generated execute theorem
relates the latched hart and frames nextPC. Clocked actual observation
still needs the update-aware menvcfg round.

For arbitrary old and new words, the Sail sstatus lifting operation
followed by the source mstatus write mask produces the source sstatus
masked update. Under the checked fixed-old-field profile and legal MPP,
source legalization of the lift gives the expected sstatus result. The
generated nonvirtual sstatus program reduces to the generated mstatus
legalizer on that lift. The remaining symbolic execution and result
agreement for the generated mstatus core serves both CSR addresses.

The 1878-source serial build exited successfully. Build log:
`/tmp/opencode/q963-full.log`.


### Q964–Q973. Verified 1906-source serial roster

All six machine menvcfg CSR forms now have exact labelled reset replay,
including effective writes which disable STCE and retain the sampled
STIP in the source software-pending state. The four zero-source read
forms also have a full-control round. Machine mstatus and sstatus each
have actual labelled replay for all six write/set/clear forms. The
configured generated legalization uses the arbitrary-word field equality,
the proven old status profile, and exact SD synchronization.

CLINT word fault replay covers all five word aliases at offsets one, two,
and three for base LW/LWU/SW and compressed C.LW/C.LWSP/C.SW/C.SWSP.
It preserves the real fetch width and records just the first rejected
data transaction. Loads require PMP permission for the executed
fragment, and stores check every fragment at announce time.

The 1906-source serial build exited successfully. Build log:
`/tmp/opencode/q973-full.log`.


### Q974–Q976. Verified 1919-source serial roster

Machine mcountinhibit CSRRW/I from actual retirement uses the old
inhibit register for the IR latch and the written register for CY.
The four zero-source read forms also replay exactly with full control
preservation. The common CSR round uses the appropriate retire snapshot
for this target and retains the earlier trap and status round interfaces.

Base LD at MSIP[0], mtimecmp[0] and mtime plus one, two, three, five,
six, or seven now has exact labelled reset replay of the first rejected
subword, without a permission premise for the later unexecuted chunks.
At offset four the source and generated physical proofs preserve the
distinct W4 routes: MSIP rejects the first fragment; either timer
returns its high half before the next address faults.

The 1919-source serial build exited successfully. Build log:
`/tmp/opencode/q978-full.log`.


### Q977–Q980. Verified 1929-source serial roster

All six machine mcountinhibit CSR forms are in labelled reset replay.
Its writes still use pre-write IR for retirement and post-write CY
for the cycle tick. Machine mcycle and minstret zero-source reads
return the execution-stage counter, before the completing macro's
retirement and cycle updates.

The list-valued MMIO replay embeds earlier labelled rounds and adds
the actual LD plus four routes. MSIP has a singleton W4 fault. Each
timer route records the successful high-half W4 read followed by the
next-address W4 BusFault. The combined reset theorem retains the ordered
MMIO list, exact source observation and architectural outcome, and lifts
the replay into the relaxed board. The prior singleton-compatible replay
remains available.

The 1929-source serial build exited successfully. Build log:
`/tmp/opencode/q980-full.log`.


### Q981–Q998. Verified 1959-source serial roster

Machine mcycle/minstret CSRRW/I is checked through the typed observed
outcome matcher. The shared counter round uses the written value in the
body, retains CY behavior, and suppresses this instruction’s retirement
increment when it writes minstret. The four set/clear forms also passed
through the typed observed matcher in q988. Zero-source set/clear preserves
the sampled IR latch. The combined reset dispatch passed in q995.

Base SD at CLINT offsets one, two, three, five, six and seven is checked
at source and physical stages. The generated address announcements
check all PMP fragments before the first data write. That write rejects
with a single W1 or W2 BusFault carrying the matching low source bits.
Virtual, clocked and typed observation adapters passed in q985. The
single-transaction CLINT outcome dispatch and generic ordered store-fault
evidence passed in q987.

The SD plus four source semantics passed in q986. Both W4 fragments
are permission-checked before data effects. MSIP rejects its first
fragment, while either timer keeps the first high-half device update
through the terminal W4 fault. The typed clocked proof preserves that
updated CLINT state through trap handling and tick. The labelled reset
matcher retains the ordered successful write followed by the fault, with
the terminal address as the exact trap value.

The generated permission checks and instruction bodies for cycle, time
and instret aliases now pass for both allowed and denied zero-source
read forms. The denied S/U observed outcome passes in q991 and preserves
the instruction word as the illegal-instruction trap value. Exact successful
M/S/U reads and attempted writes to the read-only aliases passed through
the complete typed labelled reset dispatch in q995. The legal time alias
returns the pre-tick device value. Rejected alias writes preserve the raw
instruction as the trap value for all six write-capable forms.

The 1959-source serial build exited successfully. Build log:
`/tmp/opencode/q998-full.log`.

### Q999–Q1020. Verified 1999-source serial roster

The C.SD/C.SDSP six-offset and plus-four typed rounds passed in q999
and q1002. The singleton outcome matcher for the six subword offsets
passed in q1000. The ordered plus-four reset dispatch passed in q1002.

The privilege-only denied read matchers for the machine counters and
counter enables, including U-mode access to scounteren, passed in q1002.
The common labelled reset dispatch passed in q1002. The corresponding
C.LD/C.LDSP six-offset and plus-four paths passed typed checking in q1003
and labelled reset checking in q1004. Odd-address LH/LHU and SH source,
actual instruction and typed clocked proofs passed through q1006. Loads
check the first W1 fragment before its BusFault. Stores precheck both W1
fragments before recording the same first-width fault. Their common
device outcome dispatch passed in q1008 and labelled reset dispatch
passed in q1009.

PMP symbolic address writes now match the generated 54-bit mask and
lock handling. The actual pmpaddr0 CSR dispatch and the arbitrary
entry 0 through 14 selected projection passed in q1008. The address
proof for entry 15 requires backing Sail slot 16 to be unlocked or
non-TOR. This invariant is absent from the current boundary relation.
The full R_pmp address-write preservation theorem passed in q1013.
The actual packed configuration CSR matches byte legalization and frames
all 64 backing slots. Its source R_pmp relation passed in q1015. The
local backing-slot guard holds at exact reset and is preserved by the
actual configuration writes checked in q1016. The pmpaddr0 CSRRW/I
typed clocked and observed matchers passed through q1016, with the
labelled reset dispatch checked in q1018.

The full-aperture aligned W1/W2 load/store fault proofs passed through
typed observation in q1018. Their device outcome dispatch passed in q1019.
These rules cover LB/LBU/SB and aligned LH/LHU/SH throughout the CLINT
window. The earlier exact split rules cover odd halfwords at the modeled
slots. The broader odd-halfword source draft is saved at
`/tmp/opencode/ScalarAccessBoardExactPmaClintOddHalfwordWindowSource-draft.v` and is outside the proof roster.
The pmpcfg0 and pmpcfg2 CSRRW/I machine execution, source retirement and
old packed readback passed in q1018. The packed configuration board
adapters were scoped out at this checkpoint.

The bounded pmpaddr CSR theorem covers all sixteen generated addresses.
It checks exact read and writeback and preserves the full source PMP
relation. The last address carries the explicit backing-slot guard.
The complete 1999-source serial build exited successfully in q1020.
Build log: `/tmp/opencode/q1020-full.log`.

### Q1021–Q1024. PMP write replay and CLINT odd halfwords

Exact labelled reset replay accepts machine CSRRW and CSRRWI for
pmpcfg0, pmpcfg2, and all sixteen pmpaddr addresses. The typed retirement
bridges recover the actual fetch and preserve the exact board boundary.
The pmpaddr15 case requires backing slot 16 to be unlocked or non-TOR.
A separate finite-schedule theorem derives this guard from reset whenever
each actual write to the backing configuration register installs a safe
slot 16 byte.

The odd halfword CLINT source and generated physical proofs cover accesses
whose two bytes fit inside the window. A load needs permission for its
first byte, which faults. A store checks both byte permissions before its
first data write faults, and its device observation uses the normalized
low byte.

Targeted serial build logs are in `/tmp/opencode/q1024-serial.log` and
`/tmp/opencode/q1024-serial2.log`.

### Q1023–Q1025. Extended reset dispatch

Odd-address LH, LHU and SH within the CLINT window now replay from typed
Sail observations in both exact reset schedules. The source observation
keeps the first rejected byte, and the device trace carries the normalized
store byte. The ordered MMIO schedule retains the same architectural trap.

Machine CSRRS, CSRRC, CSRRSI and CSRRCI now replay exactly for pmpcfg0 and
pmpcfg2. A zero source reads the old packed value and leaves the packed
configuration unchanged. A nonzero source combines its bits with the old
value before legalization. The trace-aware reset theorem can discharge the
pmpaddr15 guard directly from safe configuration writes in the schedule.

The shared reset and MMIO replay targets passed in
`/tmp/opencode/q1024-serial5.log`.

### Q1026, Q1028–Q1030. Indexed PMP set/clear and rejected accesses

The exact labelled and ordered MMIO reset replays include all sixteen
pmpaddr addresses for CSRRS, CSRRC, CSRRSI and CSRRCI. A zero source reads
back the old value without writing. The slot 16 guard applies to actual
writes to pmpaddr15. The packed configuration and indexed address
rounds now share fetch, execution, retirement and clock composition.

The same replays include S/U attempts to access the implemented PMP CSRs
and M/S/U attempts to access unimplemented pmpcfg and pmpaddr slots.
Typed rejection preserves the encoded instruction as the illegal trap
value for all six CSR instruction forms.

The updated reset and MMIO replay targets passed in
`/tmp/opencode/q1024-serial8.log`.

The full 2026-source serial proof roster passed. Build log:
`/tmp/opencode/q1030-full.log`.

### Q1027. CLINT split faults across the window and ordered PMP guard discharge

Both exact reset replays now cover typed base W4/W8 loads and stores whose
access range fits inside the CLINT window and whose native split width is
W1 or W2. The source and generated Sail fault on the first fragment.
Loads require the first read permission, and stores check every fragment
permission before the first data write. The architectural trace retains
the original fault address and the device trace carries the fragment width
and normalized store payload.

The ordered MMIO reset theorem now derives the pmpaddr15 backing slot
16 guard from reset when the schedule's events satisfy
`scalar_pmp_slot16_event_safe`. The 2033-source serial proof roster
passed in `/tmp/opencode/q1031-full.log`.

### Q1032. Packed PMP CSR write event safety

For actual Sail pmpcfg0 and pmpcfg2 writes starting with a safe backing
slot 16, every event in the packed configuration update and subsequent
readback satisfies `scalar_pmp_slot16_event_safe`. The theorem applies
to a run of `Sail.write_CSR` under the exact scalar-board physical handler.
The targeted serial build passed in `/tmp/opencode/q1032-pmpcfg-trace.log`.

### Q1033. W4 CLINT routing

An in-window W4 fragment is accepted by the Sail CLINT width decoder
at offsets 0, 0x4000, 0x4004, 0xBFF8, and 0xBFFC. At the other
in-window offsets the device returns `BusFault` and keeps its state
for either a read or a write. The width classification and rejection
theorems passed in `/tmp/opencode/q1033-targets.log`.

### Q1031. Compressed CLINT split faults

Both exact reset replays now include the ordinary and SP forms of C.LW,
C.LD, C.SW, and C.SD when the complete access fits in the CLINT window
and the native W1/W2 first fragment faults. The proof uses the actual
compressed fetch and typed Sail execution and reuses the base physical
fragment proofs. The typed observation and outcome targets passed in
`/tmp/opencode/q1033-compressed-observed.log`. Both replay targets
compiled in `/tmp/opencode/q1034-targets.log`.

### Q1034. Typed packed PMP instruction-body event safety

Actual Sail execution of CSRRW, CSRRWI, CSRRS, CSRRSI, CSRRC, and CSRRCI
against pmpcfg0 and pmpcfg2 preserves the slot 16 event condition from
a safe starting state, including the zero-source read-only cases.
The checked statements cover the instruction bodies under the exact
scalar-board physical handler. The targeted checks are in
`/tmp/opencode/q1034-targets.log` and `/tmp/opencode/q1034-modify-target.log`.

### Q1036. Split W8 with a successful first word

For a misaligned in-window W8 with native W4 fragments, an accepted
first fragment starts at the high word of MTIMECMP or MTIME. The second
fragment is rejected. The checked bus traces give a successful W4
operation followed by the fault, and the store trace retains the
completed high-word update.

The full 2042-source serial proof roster passed in
`/tmp/opencode/q1036-full.log`.

### Q1037. Base active-shell event safety

The generated active base-instruction shell produces a slot 16 safe
trace when the supplied dispatch, reentrancy, fetch, decode, and
instruction-body traces are safe. The checked composition includes
the shell's register reads and next-PC write. The full clocked round
still requires the individual certificates for its other phases.
The shell target passed in `/tmp/opencode/q1037-active-target.log`.

The canonical Sail tick has a checked safe event trace under the
scalar-board physical handler. The resulting macro theorem transfers a
safe actual `try_step` trace to the corresponding always-ticking macro
trace. The same target batch checked the base matched-fetch CLINT W8
load/store rounds that derive their accepted first-word timer from the
generic split address. See `/tmp/opencode/q1037-next-targets.log` for
those successful targets.

The compressed C.LD/C.LDSP and C.SD/C.SDSP matched-fetch rounds also
derive their timer target from the generic accepted split address.
Their dedicated target passed in `/tmp/opencode/q1036-compressed-prefix.log`.

### Q1035 and Q1039. Split W8 first-fragment and second-PMP faults

For a split W8 wholly inside the CLINT window whose first W4 is rejected
by the device, the source and generated Sail stop on that fragment.
The Bare virtual access, active execution and matched-fetch rounds
checked with the same fault address. Stores require both fragment
permissions before reaching the first device write.

When the first word is a valid timer high word and the second PMP
check denies access, the source load's trace contains the successful
first read and no second device transaction. The source store faults
before either store goes to the device. Both source results and the
first-fragment rounds passed in `/tmp/opencode/q1039-clint-targets.log`.

### Q1038. Interrupt phase event safety

The breakpoint reentrancy phase produces a safe event trace for every
starting state. Interrupt dispatch has a checked certificate when
`mie = 0`, and the generic dispatch theorem derives safety from a
safe `getPendingSet` trace. The check is in the interrupt target of
`/tmp/opencode/q1040-targets.log`.

The typed base observations for first-W4 device faults and the generated
physical load proof for second-PMP denial passed. The full 2055-source
serial roster passed in `/tmp/opencode/q1040-full.log`.

### Q1041. Successful Sail try_step trace composition

The actual successful `try_step` trace is safe if the interrupt-update
and active execution fragments are safe. The checked composition
covers counter sampling, PC and instret updates, and the retirement
event and trigger bookkeeping. The scalar-handler corollary identifies
the observed trace by determinism. The check is in the TryStep target
of `/tmp/opencode/q1041-targets.log`.

The base first-W4 device fault is included in ordered MMIO reset replay
as a fault transaction with an empty successful prefix. The load
and store retain the original fault address, and the store exposes
the normalized first word. The replay target compiled in
`/tmp/opencode/q1042-targets.log`.

### Q1039. Generated W8 second-PMP fault

The generated Sail physical load stops on the denied second PMP check
after its first timer read. The store's physical announce stops on
the denied check before issuing either store. The Bare virtual lifts
preserve the second fragment address for the architectural trap.
The store and virtual targets compiled in `/tmp/opencode/q1043-targets.log`.

### Q1044–Q1045. Compressed first-W4 replay and checked clock phases

The first rejected W4 device access is now included in ordered reset
replay for C.LD/C.LDSP and C.SD/C.SDSP. The split classification derives
the native W4 residue and identifies either a timer high-word decode or
a first-fragment decoder rejection. These targets compiled in
`/tmp/opencode/q1044-targets.log`.

The base W8 second-PMP-denial load and store matched-fetch rounds passed
with their different MMIO traces and the same second-fragment trap
address. The exact board `read_mip` and `update_mip` event certificates
passed under the board's MISA.S condition. The update certificate
covers STCE and the platform callback and can discharge that phase of
the successful `try_step` proof. These four targets passed in
`/tmp/opencode/q1045-targets.log`.

### Q1046–Q1048. Ordered reset replay for second PMP denial

Base LD/SD and compressed C.LD/C.LDSP/C.SD/C.SDSP with a timer high-word
first fragment now replay from reset when the second W4 PMP check denies.
A load retains its successful first W4 read. A store has an empty MMIO
trace because the announce phase denies before the write. Both report
the second fragment as the architectural trap value. The schedule still
projects the typed outcomes and executes in the relaxed board relation.

Machine interrupt dispatch event safety now covers nonzero as well as
zero `mie` under the exact board's MISA.S condition. The aligned fetch
shell composes certified check and access fragments. The full 2082-source
serial roster passed in `/tmp/opencode/q1048-full.log`.

### Q1049–Q1050. Full-window PMP denial and packed PMP clock traces

For Bare W8 accesses confined to CLINT and split into native W4 fragments,
the source and generated Sail paths now agree when PMP denies the first
fragment anywhere in the aperture. The load and store both retain the
original trap value and have no MMIO transactions. The ordinary and
compressed clocked store proofs also cover second-fragment PMP denial
anywhere in the aperture. The announce phase checks both fragments before
the device write and returns the second address with no MMIO transactions.
Those typed and ordered matcher targets passed in
`/tmp/opencode/q1052-targets.log`.

The packed PMP CSR clock composition covers all six write/set/clear forms.
It derives the slot 16 precondition for execute from the initial state,
the checked interrupt update, and the certified fetch. It compares the
actual retirement and clocked traces. The composition passed in
`/tmp/opencode/q1051-targets.log`. The update/sample register frame, PMP
lookup trace, and split fetch shell also passed their targeted builds.

### Q1051–Q1053. Certified ordered replay and narrow split stores

The certified schedule theorem derives the accepted input, event safety,
and the next slot 16 guard at each boundary. Its reset corollary supplies
the initial guard. The exact ordered MMIO replay checks a schedule whose
round certificates can depend on that guard and returns the projected
outcomes, ordered MMIO traces, final relation, and final slot 16 guard.

The full-aperture second-PMP-denied W8 store matcher is part of the checked
labelled dispatcher for ordinary and compressed stores. Source and
generated physical leaves also check stores split into W1/W2 when PMP
denies any fragment after allowing all preceding fragments. The
announcement stops at that address and produces no device transactions.
These targets passed in `/tmp/opencode/q1053-targets.log`; that targeted
batch also reported a separate board-fetch proof error.

The full 2111-source serial roster passed in `/tmp/opencode/q1054-full.log`.
Ordered reset replay now includes first-PMP-denied W8 loads and stores
for LD/SD and C.LD/C.LDSP/C.SD/C.SDSP across the CLINT window. No MMIO
operation takes place, and the trap value is the original access address.

### Q1054–Q1055. Exact fetch and all indexed PMP CSR event certificates

The exact machine-mode Bare fetch proof now builds its aligned W4 or
two-W2 physical reads from the RAM, PMP, PMA and HTIF premises. It
certifies the actual fetch trace used by the packed PMP CSR clock proof.

All sixteen indexed PMP address CSR instructions now have checked
read/write and successful typed execution event certificates for the six
write/set/clear forms. Their clock composition uses the regular
interrupt, decode, retirement and clock phases with a certified fetch.
The indexed CSR certificate itself needs only the implemented index
bound for PMP slot contents. Source/Sail equality of a pmpaddr15 write
still needs the backing slot 16 guard, which is tracked by schedule
replay. The exact fetch and indexed clock targets passed in
`/tmp/opencode/q1055-targets.log`.

The full 2137-source serial roster passed in `/tmp/opencode/q1056-full.log`.
The roster covers ordinary and compressed ordered MMIO matchers for
in-window narrow splits. Store cases use the earliest denied W1/W2 PMP
fragment and perform no MMIO writes. The load cases use a denial of the
first W1/W2 PMP fragment and perform no MMIO reads. The exact trap value
is the denied fragment's address. The classification and dispatcher
that derive these cases from permissions remain in check.

The strengthened exact-board fetch setup carries the fetch domain,
machine privilege, and ELP from the incoming state through interrupt
update, retirement sampling, and actual fetch. The packed and indexed
PMP clock proofs use this setup. The general exact-board CSR certificate
now constructs a safe scheduled round from the certified execute and
active phases. Its retirement and clock traces come from the checked Sail
programs and the one-tick input condition. The corresponding Q1056
targets passed before the narrow store classification target.

### Q1057. Typed PMP CSR round certificates

The exact-board certificate now handles each typed packed PMP configuration
and indexed PMP address CSR write, set and clear form. It derives the round's
slot 16 event safety from the initial RAM-fetch domain, machine privilege,
ELP and the actual Sail phase runs. The packed configuration certificate
uses the incoming slot 16 guard. The indexed-address certificate uses the
implemented CSR index bound and certifies the trace without that guard.
The source/Sail relation still tracks the backing slot guard for pmpaddr15
writes. The typed certificate compiled in
`/tmp/opencode/q1057-targets.log`.

The full 2146-source serial roster passed in
`/tmp/opencode/q1058-full.log`. It includes the typed PMP CSR round
certificates, classified narrow loads and classified W8 stores. Each
of those CLINT classifiers covers the ordinary and compressed forms.
The classified dispatcher still depends on the complementary store
and load classifiers.

### Q1058. Canonical PMP CSR active phase

The checked canonical constructor assembles the actual Sail active run
from interrupt dispatch, reentrancy, fetch and typed execute results.
The packed and indexed CSR corollaries now derive the one-round
certificate from these phase runs without a supplied active-phase run
or outcome. Both canonical targets passed in
`/tmp/opencode/q1058-targets.log`. The schedule replay corollary
depends on this construction and is being checked separately.

### Q1059. Classified CLINT split branches in ordered replay

The full 2155-source serial roster passed in
`/tmp/opencode/q1059-full.log`. The exact labelled MMIO dispatcher
now accepts the classified narrow and W8 word-split inputs for ordinary
and compressed loads and stores. The classifiers select the branch
from PMP permissions and CLINT register decoding. They preserve any
successful first read or write before a later rejection and distinguish
PMP denials that produce no device request. The compiled geometry
theorem derives the narrow or two-W4 shape from an in-window misaligned
address and width. Its observed round adapters are in check.

### Q1058–Q1059. PMP CSR certificates threaded through reset replay

The checked exact reset replay for a schedule of packed or indexed PMP
CSR instructions now obtains each round's event safety from the actual
Sail phase witnesses and the guard established at the previous
boundary. It returns matching source observations, ordered MMIO,
final memory and the final slot 16 guard. This corollary still takes
the existing labelled replay input for each round. The subsequent
corollary that derives that input from the typed phases is in check.
The certified reset replay compiled in
`/tmp/opencode/q1059-targets.log`.

### Q1060. CLINT geometry and aligned PMP faults in reset replay

The full 2177-source serial roster passed in
`/tmp/opencode/q1060-full-retry.log`. For an in-window misaligned
load or store, the ordinary and compressed matchers now derive the
split shape from the permitted width and the address alignment, then
replay the ordered MMIO trace for the resulting PMP and device path.
Aligned ordinary and compressed operations whose PMP check denies
access also enter the ordered reset replay. Their trap value is the
original address, and the device trace is empty.

### Q1061. PMP CSR reset replay derived from observed phases

The typed PMP CSR reset replay now derives both the observed labelled
input and the guarded event certificate from the actual Sail phase
witnesses. The schedule specifies a fixed tick and disables forced
wait exit; the proof uses the actual fetch, CSR execution and interrupt
phase runs. The result retains exact outcomes, ordered observations,
the source lift and slot 16 safety at every boundary. This corollary
passed in `/tmp/opencode/q1060-targets.log`. Separate checked lemmas
cover the Illegal Instruction execute trace of denied and unimplemented
PMP CSR operations and lift safety through the outer exception control
given a safe handler trace.

The full 2180-source serial roster passed in
`/tmp/opencode/q1061-full.log` with the phase-derived reset replay,
the denied PMP CSR execute safety lemma and the outer exception control
safety lemma.

### Q1062. Native CLINT rejection and nonretiring PMP phases

The full 2190-source serial roster passed in
`/tmp/opencode/q1062-full.log`. The native CLINT decoder classifies
aligned widths and register offsets. Checked source and generated
store paths retain the singleton rejected write through ordinary and
compressed matched-fetch rounds. The native load path has checked
source and generated physical proofs. The PMP certificate also covers
the actual denied active phase and the generic nonretiring
instruction shell given certified trap-handler phases.

### Q1063. Aligned CLINT fault classification in ordered replay

The full 2202-source serial roster passed in
`/tmp/opencode/q1063-full.log`. The aligned ordinary and compressed
load and store classifiers derive the exact fault case from the
native PMP check and CLINT decoder. PMP denial has an empty device
trace. When PMP allows an unsupported width or register offset, the
trace contains the singleton rejected read or write. The Machine
synchronous trap core now has a checked slot 16 certificate. The
delegation and complete Machine PMP trap round remain in check.

### Q1064. Checked CLINT aperture load faults and exception delegation

The full 2208-source serial roster passed in
`/tmp/opencode/q1064-full.log`. The geometry proof covers positive
scalar accesses up to eight bytes at either CLINT aperture edge.
A crossing fails the Sail PMA check before any CLINT transaction.
The Bare load proof and its ordinary and compressed observed-round
matchers preserve the empty ordered device trace. Aligned accepted
load and store addresses also have checked CLINT register classifiers.
The PMP exception delegation trace now preserves slot 16 safety.

### Q1065. Checked Machine exception trace and native CLINT route cases

The full 2211-source serial roster passed in
`/tmp/opencode/q1065-full.log`. The Machine exception wrapper preserves
slot 16 safety through actual delegation, synchronous trap handling
and the generated next-PC write. The observed unimplemented PMP phase
also determines the architectural outcome. The native CLINT route
classifier distinguishes PMP denial, permitted decoder rejection and
permitted access to a supported register.

### Q1066. Unified CLINT aperture routing and successful native loads

The full 2215-source serial roster passed in
`/tmp/opencode/q1066-full.log`. One classifier covers all scalar
load and store ranges that touch the CLINT aperture. It identifies
PMA denial across either edge and splits interior ranges by
alignment, PMP and decoder result for native accesses, and by
fragment width for misaligned accesses. Ordinary and compressed
native load replay now derive the accepted register from the decoder
and record the exact singleton ordered read. The ordinary store
proof also derives its register and exact singleton ordered write.

### Q1067. CLINT aperture edge branches in ordered reset replay

The full 2217-source serial roster passed in
`/tmp/opencode/q1067-full.log`. Ordinary and compressed loads and
stores that cross either CLINT edge now dispatch directly in the
ordered reset replay. The observed rounds retain the architectural
fault address and an empty device trace. A source theorem also
covers every misaligned Bare load intersecting CLINT, using the
crossing PMA denial or the applicable interior split proof.

### Q1068. Native CLINT success in ordered reset replay

The full 2219-source serial roster passed in
`/tmp/opencode/q1068-full.log`. Ordinary and compressed aligned
load and store rounds now use the native decoder to select the
register in the labelled ordered replay. The successful cases retain
their single ordered device transaction and, for stores, the exact
device state update. The unified Bare source store proof covers
misaligned requests intersecting either aperture edge and all
interior split cases, including a committed prefix before faulting.

### Q1069. Whole-aperture Bare source and exact Machine PMP round

The full 2226-source serial roster passed in
`/tmp/opencode/q1069-full.log`. Every scalar Bare load or store
intersecting CLINT now has a source execution and ordered bus
route witness. In the aligned case the PMP and decoder results
compute the access outcome. In the misaligned case the source
execution traps, preserving the ordered effects of any accepted
device prefix. The exact Machine unimplemented PMP CSR certificate
uses the actual interrupt, fetch and execute phases and the
nonretiring handler and tick to prove slot 16 event safety for the
round. The Supervisor synchronous trap core and exception wrapper
also passed their event-safety proofs.

### Q1070. Mixed PMP and certified MMIO replay

The full 2229-source serial roster passed in
`/tmp/opencode/q1070-full.log`. Exact replay from reset now accepts
typed successful PMP CSR phases, Machine unimplemented PMP CSR
phases, and any labelled MMIO round with a slot 16 certificate.
The replay produces ordered source observations and proves final
memory and boundary correspondence and the final slot 16 guard.
The lower-privilege denied PMP active-phase observation and ordinary
pending interrupt dispatch safety also passed. The Bare misaligned
load theorem now exposes the exact ordered device prefix for crossing,
narrow-fragment and two-word cases.

### Q1071. Translated aligned CLINT faults and Bare lower-privilege fetch

The full 2235-source serial roster passed in
`/tmp/opencode/q1071-full.log`. The translated aligned source load
and store proofs preserve the original virtual fault address and the
post-walk TLB. They give the exact ordered translation prefix followed
by either no device transaction on PMP denial or a rejected device
transaction after PMP permission. The aligned generated store rejection
proof applies to the physical continuation without requiring Bare mode.
The Supervisor and User Bare fetch certificates derive exact slot 16
event safety for W4 and split-W2 instruction fetches.

### Q1072. Shared generated CLINT physical access

The full 2237-source serial roster passed in
`/tmp/opencode/q1072-full.log`. The Bare aligned CLINT load and store
faults reuse the physical continuations for their translated
counterparts. The translated store continuation composes the actual
address-translation run, with distinct pre- and post-translation
states, with the physical store fault. Ordinary Machine and Supervisor
illegal-instruction rounds now have a fixed-clock slot 16 certificate
through the actual trap handler.

### Q1073–Q1075. Physical MMIO addresses and virtual trap values

The ordered MMIO load fault rule accepts a physical fault transaction
and an independent architectural trap value. Existing same-address
proofs keep their original lemma interface. The translated CLINT load
checks cover a rejected device read and a successful native W4/W8
read, with an exact source and generated read-only page walk. The
shared projection removes the served RAM walk from MMIO and retains
the ordered device suffix. The generated store success leaves check
the selected native write, post-write device state, and composition
after translation.

The async interrupt shell and actual Machine and Supervisor trap
handlers passed the slot 16 event-safety checks. The PMP CSR round
certificate now also derives the guard for actual denied Bare
Supervisor and User rounds with either a privilege-denied or an
unimplemented PMP CSR. The serial rebuild of the ordered replay
dependents is in progress.

### Q1076. Verified translated CLINT and pending-interrupt checkpoint

The full 2252-source serial roster passed in
`/tmp/opencode/q1076-full.log`. The proof audit checked 263 touched
sources. The roster includes the generated accepted CLINT store for
native W4/W8 after translation, the rejected aligned load after a
read-only walk, and the actual exact pending-interrupt certificate
and its labelled replay phase. The next targeted batch extends the
translated access proofs toward observed replay and checks the WFI
and MRET phase certificates.

### Q1077. Checked WFI replay and translated split-store source

The targeted checks in `/tmp/opencode/q1076-targets.log` and
`/tmp/opencode/q1077-targets.log` establish the actual WFI idle, wake,
entry and clock phases. The mixed replay now matches these rounds
alongside PMP CSR accesses and pending interrupts, and threads the
slot 16 guard across the schedule. The ordered replay accepts a union
of checked matchers and can append schedules at an identical Sail
state and memory boundary. The MRET and SRET round work is tracked
separately from these WFI checks.

The translated ordinary aligned store fault now checks through the
actual fetched macro. The source narrow-split and two-W4 store
proofs keep the served walk and the original virtual fault value.
A first or second PMP denial issues no store to CLINT, a first decode
rejection issues one faulting write, and a second decode rejection
keeps the first accepted write and changed CLINT state. The updated
aligned translated load bridge pairs both PMP denial and CLINT
decoder rejection with an actual read-only walk. The native success
and observed matchers are under targeted verification.

### Q1078. Verified mixed WFI and translated CLINT checkpoint

The full 2277-source serial roster passed in
`/tmp/opencode/q1078-full.log`. The proof audit checked 288 touched
sources. The roster includes the mixed replay of actual WFI entry,
waiting and wake, the ordinary aligned translated CLINT store fault
through a complete fetched macro, and the narrow and W8 translated
split-store source classifications. The actual generated Sv39 walk
bridges for aligned CLINT load and store preserve the source device
result. MRET and SRET instruction bodies now have checked slot 16
trace safety. Their exact round endpoint and mixed replay adapters
are under targeted verification.


### Q1079. Checked translated load fault and first-fragment witnesses

The serial roster build passed all 2279 proof sources
(`/tmp/opencode/q1079-checkpoint.log`). The proof audit checked 290 touched
sources, and `git diff --check` passed. This checkpoint registers the
complete aligned translated CLINT load fault round and the source witness
for a fault on the first translated load fragment. The labelled aligned
load adapter, translated load success round, and xRET certificate
extensions remain targeted work.


### Q1080. Checked xRET, configured WFI entry and User PMP denial

The serial roster build passed all 2294 proof sources
(`/tmp/opencode/q1080-checkpoint.log`). The proof audit checked 305 touched
sources, and `git diff --check` passed. The checked mixed reset replay
includes MRET and SRET, preserves the PMP slot 16 guard, and reflects
ordered system and MMIO observations. The aligned-phase witness constructs
interrupt sampling, dispatch, and fetch from configured register and RAM
facts. Its configured-prefix corollary appends an actual MRET to User and
a PMP CSR denial, with the User fetch domain supplied at the MRET endpoint.
The checked translated CLINT additions cover narrow first-fragment load
faults, failed physical and virtual narrow split stores, and the page
geometry that bounds the first translated fragment.


### Q1081. Checked ordinary translated CLINT store observation

The serial roster build passed all 2301 proof sources
(`/tmp/opencode/q1081-checkpoint.log`). The proof audit checked 312 touched
sources, and `git diff --check` passed. A translated aligned ordinary
CLINT store now has checked labelled MMIO matchers for success and fault,
including the exact timer update and the ordered bus observation. The
translated aligned load success setup and complete source round passed.
The narrow split-store PMP bridge and width-normalized misaligned store
suffix projection passed. The xRET replay exposes the per-round
certificate mapper for reuse in mixed schedules.

### Q1082. Translated load fault and first-fragment store proofs

The serial roster build passed all 2305 proof sources. The audit checked
316 touched proof sources. The ordinary aligned translated CLINT load
fault adapter preserves the virtual trap address and observes the physical
request when the device rejects it. For narrow split stores the generated
Sail walk now reaches the first physical PMP check, and denial leaves the
CLINT transaction suffix empty. The physical device-address failure and
the virtual first-fragment result with an arbitrary trailing range list
also passed.

### Q1083. Checked WFI wake and forced trap, MRET endpoint, and translated faults

The serial roster build passed all 2316 proof sources. The audit checked
327 touched proof sources. The WFI wake witness derives the generated
interrupt sampling and wake test. On a forced Supervisor exit with TW set
and no enabled pending interrupt, the generated Sail program takes the
illegal instruction path, clocks once and emits a slot 16-safe trace.
This forced path has a Sail certificate. The labelled board replay still
uses the ordinary board interrupt input for its waiting steps.

The MRET endpoint proof transports PC and the registers needed for a
concrete two-round MRET-to-User PMP denial. The compressed aligned
translated CLINT store fault source and observation adapter both passed.
An ordinary translated W8 split load now checks denied and rejected
fragments, including faults after the accepted low word of mtime.
The narrow translated store device bridge also passed.

### Q1084. Derived User fetch domain, WFI decision, and translated first fragments

The serial roster build passed all 2325 proof sources. The audit covered
336 touched proof sources. The configured MRET-to-User PMP CSR denial
now derives the endpoint Bare fetch domain, SXL and retained PMP state
from the actual incoming state. The preceding setup remains a premise.
The WFI decision classifies incoming waiting states from the sampled
pending mask. The source forced Supervisor exit selects a labelled
illegal-instruction trap. The default, unforced board input leaves the
same quiescent hart waiting.

The compressed aligned translated CLINT store success source round
passed. The narrow translated store device rejection now runs the
generated page walk before the rejected write. The ordinary translated
first load classifier distinguishes nonstandard width, native PMP or
device rejection, and the admitted timer-word continuation.

### Q1085. Compressed translated observations and W8 first-store faults

The serial roster build passed all 2336 proof sources and the audit
covered 347 touched proof sources. The compressed
aligned translated CLINT load fault and successful store now have checked
source observation adapters. The ordinary narrow split store has a
matched-fetch source round through the first failing fragment. The W8
split store proofs cover physical and virtual first-fragment PMP denial
and device rejection. The accepted first timer-word store threads the
updated device state forward. The generated Sail forced Supervisor WFI
step has an illegal-instruction macro observation and a slot 16 certificate.

### Q1086. Ordinary translated replay and the scheduled WFI trap label

The serial roster build passed all 2346 proof sources and the audit
covered 357 touched proof sources. The ordinary aligned translated CLINT
replay composes the checked read and write success and fault matchers.
The generic reset replay composes typed xRET rounds with any labelled
MMIO matcher whose rounds supply slot 16 certificates. The scheduled
Supervisor WFI trap now has the same illegal-instruction label on both
sides with the fixed board input. The verified translated first-fragment
proofs include the accepted timer-word read, the generated accepted
first write, and a native-width physical read fault.

### Q1087. Compressed translated replay and the concrete reset WFI prefix

The serial roster build passed all 2358 proof sources and the audit
covered 369 touched proof sources. The ordinary and compressed aligned translated CLINT load and store success and fault
matchers now compose with typed xRET in the exact reset schedule. The
concrete reset WFI instruction supplies actual entry and idle rounds to
the certified schedule. The ordinary narrow translated split store has a
checked labelled replay matcher. The W8 store case in which the first
timer write succeeds and the later fragment faults carries the generated
walk trace, updated timer, and post-walk register frame. Aligned CSR
phases, EPC observation, and the concrete zero-destination CSR execute
adapters also passed.

### Q1088. Reset TOR configuration and exact WFI schedule labels

The serial roster build passed all 2361 proof sources and the audit
covered 372 touched proof sources. The reset TOR setup computes the
three source CSR updates for `pmpaddr0`, `pmpcfg0`, and `mepc`, and
proves that the resulting execute-only TOR entry admits the selected
User word fetch. The handwritten forced-WFI macro produces the
illegal-instruction trap under the explicit forced-exit input. The
certified reset WFI prefix now fixes its generated schedule labels to
`HWfiEntered` and `HWfiIdle`. The translated CLINT first-store
classifier separates first-fragment failure from the admitted timer
write.

### Q1089. Reset WFI replay and translated split memory observations

The serial roster build passed all 2375 proof sources and the audit
covered 386 touched proof sources. The WFI reset witness now replays
the entry and idle labels against the source system, and establishes the
final boundary, retained memory, and slot 16 trace safety. The generated
scheduled Supervisor WFI trap establishes a related architectural
endpoint under the explicit force-exit input and trap premises. The
combined forced-trap macro is in the next build.

Typed xRET replay now also admits both ordinary and compressed narrow
translated split-store faults. The verified translated first-load
proofs cover the admitted timer read and native-width early fault over
a trailing range list. The accepted first-store physical proof shows
payload identity, the exact source transaction, and the generated timer
update. The W4 high-load fault adapters cover source and Sail rejection
after the first successful fragment. The checked TOR prelude phases
derive actual generated rounds from their configured register state.
The AUIPC and `mepc` body proofs establish slot 16 trace safety.

### Q1090. Scheduled WFI endpoint and generated translated range adapters

The serial roster build passed all 2380 proof sources and the audit
covered 391 touched proof sources. The paired forced Supervisor WFI
macro establishes the source and Sail illegal-instruction label,
architectural endpoint correspondence, and slot 16 certificate under
the scheduled force-exit input. The exact `mepc` CSRRW certificate
combines fetch, CSR body, and postlude.

The generated translated first-load adapters now derive the page-walk
run, native first-range fault, and accepted first CLINT timer read,
with the frame outside the translated cache. The physical low store
chunk adapter expresses the exact accepted or rejected device result
for a native-width request. The accepted first-load source theorem
also exposes its exact CLINT response for the high-fragment
composition.

### Q1091. Closed WFI image and two-range CLINT store rejection

The serial roster build passed all 2386 proof sources and the audit
covered 397 touched proof sources. The concrete WFI reset image replays
the entry and idle rounds with the same labels, related final states
and memory, and safe slot 16 traces. The translated CLINT first-store
device rejection now has physical, virtual, and paired proofs over a
genuine two-range plan. It retains the page-walk prefix, preserves
memory and devices at rejection, and uses the original virtual address
as the trap value. The generic nonstandard first-load physical fault
and the second-load boundary alignment after translation also passed.

### Q1092. Concrete TOR image and generated cross-page frame

The serial roster build passed all 2391 proof sources and the audit
covered 402 touched proof sources. The generalized actual reset AUIPC
round loads x5 with either the RAM base or the next page, preserves the
configuration registers, and carries a slot 16 certificate. The
concrete TOR reset image checks each of its six instruction words at
the intended fetch address, including the User-mode PMP CSR probe.
The actual CSR and xRET rounds are tracked in the following build.

The finite waiting theorem composes any number of actual idle rounds
from an exact waiting boundary with interrupts disabled. The split
load proof pairs an accepted first CLINT read with a fault on the
second translated range. The W8 store classifier now also exports
the register frame after the actual translation and timer write.

### Q1093. Finite reset WFI and TOR setup certificates

The serial roster build passed all 2398 proof sources and the audit
covered 409 touched proof sources. The concrete WFI reset image now
runs through entry and any finite number of disabled-interrupt idle
rounds, with consecutive step indices, the source silent-step
closure and a related final boundary. The three TOR setup CSR
admissions carry slot 16 certificates and frame unmodified registers
at their clocked endpoints. The four Machine instructions in the
image have PMP flash fetch admission, and the source setup preserves
SATP. The ordinary translated CLINT load now matches the first native
range fault at the real instruction boundary. The nonstandard-width
virtual first-fragment path and the accepted first timer write with
a compatible continuation also passed. The full TOR replay and the
two-walk high-fragment fault remain in progress.

### Q1094. Matched translated CLINT instructions and replay certificates

The serial roster build passed all 2403 proof sources and the audit
covered 414 touched proof sources. The ordinary translated CLINT load
first-range fault now supplies a labelled observation. The ordinary
translated W8 split store now matches the real instruction boundary
for a committed timer write followed by a high-fragment fault.
The access-generic second-range geometry connects the source split
address and translated physical word width. The TOR matcher combines
existing PMP and MRET admissions with the pure RAM upper instruction.
The exact waiting boundary gives a slot 16 certificate for one
disabled-interrupt idle step. The concrete six-round TOR composition
and the translated W8 split-store observed adapter remain in progress.

### Q1095. Two real CLINT page walks and finite WFI trace safety

The serial roster build passed all 2411 proof sources and the audit
covered 422 touched proof sources. The compressed translated CLINT
load matches the native first-fragment range fault with a labelled
observation. Its source counterpart classifies native and nonstandard
widths and gives the corresponding device suffix. The successful
first load followed by a high-fragment fault now has two independently
reflected RAM page walks, the post-walk TLB relation and a register
frame. The accepted high-fragment word geometry limits native reads to
MSIP0 or the low word of MTIMECMP0. The first-store source classifier
covers PMP and decoder rejection after a real walk, and the accepted
timer write followed by a high-page translation fault has a checked
Sail composition. Any finite exact WFI idle suffix with zero mie has
slot 16 safe traces and preserves the guard. The reset-entry safety
composition and the concrete TOR schedule remain in progress.

### Q1096. Actual three-round TOR CSR setup

The serial roster build passed all 2414 proof sources and the audit
covered 425 touched proof sources. The TOR machine-ready boundary
gives the exact aligned Bare RAM fetch domain and preserves the
unmodified controls through each CSR round. The three actual PMPADDR0,
PMPCFG0 and MEPC rounds now compose from the post-AUIPC boundary,
including consecutive PCs, the final MEPC target and the pre-MRET
register frame. The concrete reset-to-AUIPC connection and the
MRET/User-denial tail are still under targeted checking.

### Q1097. Actual MRET and User PMP CSR denial tail

The serial roster build passed all 2415 proof sources and the audit
covered 426 touched proof sources. The TOR tail now constructs an
actual MRET into User mode and the actual aligned Bare fetch of the
denied PMP CSR, with both generated macro runs and the typed privilege
trap phases. Connecting this tail and the three certified CSR rounds
to the concrete cold-start AUIPC is still under targeted checking.

### Q1098. Exact WFI wake trace certificate

The serial roster build passed all 2416 proof sources and the audit
covered 427 touched proof sources. A waiting exact board boundary
with pending enabled interrupts now implies slot 16 safety for every
matching unforced macro run. The proof derives the actual sampled wake
decision from the source pending interrupts and uses the existing
generated wake trace certificate. The combined idle/wake classification
and the finite reset-entry trace safety composition remain in progress.

### Q1099. Six cold-reset TOR rounds and translated split access

The serial roster build passed all 2430 proof sources and the audit
covered 441 touched proof sources. The cold-reset TOR image executes
AUIPC, the PMPADDR0, PMPCFG0 and MEPC writes, MRET, and the User PMP CSR
denial in six actual generated physical macro runs. The shared label
list for the source and Sail schedules remains under targeted checking.
The WFI trace certificate now handles both idle and wake at any exact
waiting boundary. From reset, WFI entry followed by any finite number of
idle rounds has safe slot 16 traces and preserves the slot guard.
Ordinary and compressed W8 loads pair the first CLINT read with a
second translated access fault, and the compressed proof also projects
the complete labelled MMIO observation. Both instruction formats have
a matched first-fragment decoder-range case. A separate generated
composition handles an accepted first read followed by a high-page
translation fault. The ordinary W8 store now has the labelled MMIO
observation for a committed first timer write followed by a fault.

### Q1100. Ordinary split-load projection and translated store phases

The serial roster build passed all 2435 proof sources and the audit
covered 446 touched proof sources. The ordinary W8 CLINT load now
matches the labelled MMIO observation for the accepted first read
followed by a translated high access fault. The ordinary and compressed
native first-fragment decoder faults share a certified replay adapter.
A separate round fragment realizes the accepted first read and failed
high-page translation from actual page walks, including the last TLB
state. On the store side, an actual low-page walk and CLINT write now
compose with the post-write device and cache relations. The source
high-word fault lemma distinguishes PMP denial and CLINT decoder
rejection after successful translation. The high-page store
compositions and the complete split-load schedules are still in
targeted checking.

### Q1101. Bidirectional WFI rounds and exact translated fault observations

The serial roster build passed all 2442 proof sources and the audit
covered 453 touched proof sources. The WFI waiting round works in both
directions at an exact boundary, with the outcome determined by the
sampled pending interrupts. Both directions preserve the slot 16 guard
and memory, and match the actual source clock tick and trace. The TOR
round outcomes record five retirements and the exact User illegal
instruction trap. The common reset replay is still under targeted
checking. Ordinary and compressed translated CLINT first-fragment load
faults now have complete labelled MMIO observations. The compressed
W8 store matches the actual split round, including its committed first
write. Separate store proofs classify first-fragment PMP and decoder
rejection and compose the generated word-store fault fragment.

### Q1102. Actual translated split-load walks and WFI schedule replay

The serial roster build passed all 2451 proof sources and the audit
covered 462 touched proof sources. A supplied admissible WFI waiting
schedule now replays through related exact source board states and
preserves the slot 16 guard. A source schedule projection retains the
Hart and MMIO labels of a supplied ordered replay. The ordinary and
compressed translated split-load rounds now handle a successful first
CLINT read followed by a high-page translation fault. A separate
composition pairs two successful CLINT reads through both actual page
walks and preserves both device requests. The first- and second-range
split-load access faults share an ordinary and compressed replay
adapter. The compressed W8 split store now matches the complete
labelled MMIO observation, including the committed first write.

### Q1103. Common cold-reset TOR replay and translated CLINT observations

The serial roster build passed all 2460 proof sources and the audit
covered 471 touched proof sources. The six actual TOR runs from cold
reset now form a certified schedule and a common replay with a shared
label list, a silent relaxed-board schedule and slot 16 safety. The
concrete values of the shared labels are still under targeted checking.
Any supplied labelled exact source WFI waiting step now matches an
actual Sail round, with the same outcome, memory and final wait flag.
Ordinary and compressed split loads have complete labelled observations
for first-word success followed by high-page translation failure. The
compressed split store handles first-fragment PMP or decoder rejection.
The ordinary store composes the committed low CLINT write and the
high-page translation failure through actual walks. The split-load
success setup and the high-side CLINT read composition are also checked.

### Q1104. Typed six-round TOR schedule and bidirectional WFI schedules

The serial roster build passed all 2474 proof sources and the audit
covered 485 touched proof sources. The actual cold-reset TOR schedule
has five retirements and a final User illegal-instruction trap. The
trap value is the zero-extended CSR encoding 0x3a002073. A separate
projection retains the common source Hart and MMIO labels and the
final RAM equality. Any admissible finite Sail WFI waiting schedule
now has a source replay with the same Hart outcomes, step numbers and
sampled times. Conversely, a supplied exact source waiting schedule
has a generated replay with slot 16-safe traces. The fuel-bounded
construction stops on the first wake and preserves the exact board
relation and physical memory. The ordinary and compressed CLINT
split loads now have complete matched success rounds. Both store
formats have first-fragment decoder or PMP fault observations, and
the ordinary store also has a complete observation for a committed
first write followed by a high-page translation fault. A source
lemma composes two successful CLINT writes across virtual pages.

### Q1105. Shared WFI source labels and next-sample timer wake

The serial roster build passed all 2476 proof sources and the audit
covered 487 touched proof sources. The WFI schedule projects to the
shared exact source relation with empty bus and device observations
on every waiting round. At an exact waiting boundary with only the
machine timer interrupt enabled, a CLINT comparison that becomes true
after one tick now gives actual generated idle and wake rounds.
The proof gives consecutive step numbers, both sampled clock values,
the source endpoint after two CLINT ticks, unchanged ROM and RAM,
and slot 16-safe traces with the guard preserved. The closed reset
labelled waiting schedule, compressed high-page store fault, and
two successful translated device writes are in targeted checking.

### Q1106. Exact TOR source labels and successful translated load observations

The serial roster build passed all 2484 proof sources and the audit
covered 495 touched proof sources. The cold-reset TOR source replay
has the five retirement labels and the exact User illegal-instruction
label with trap value 0x3a002073, and preserves the reset RAM image.
Ordinary and compressed translated W8 loads now record both successful
CLINT reads in order. The compressed W8 store has the actual round
and complete observation for a committed low CLINT write followed by
a high-page translation fault. A separate generated composition pairs
the low CLINT read with a successful translated high RAM read. The
second successful CLINT store fragment is checked, with its full
two-walk composition still in targeted checking. For WFI with all
interrupt enables clear, the exact source and Sail waiting schedules
exhaust the supplied budget with precisely that many idle labels,
with consecutive step numbers and all sampled clock values.

### Q1107. Common reset WFI labels and mixed CLINT/RAM split load

The serial roster build passed all 2489 proof sources and the audit
covered 500 touched proof sources. From reset, WFI entry and any finite
idle suffix now share exact source and generated Hart labels and retain
the source device projection. The proof gives the sampled times and
step numbers and preserves slot 16 safety. The source-to-Sail WFI
theorem now constructs a schedule with the proved input clock and
waiting-state conditions. The next-sample timer wake also has a
matching exact source schedule. The generic certified matcher now
projects entire reset schedules to exact source labels. The ordinary
translated W8 load has a complete matched round for a low CLINT read
and a high RAM read. The store composition pairs an actual low CLINT
write with a high word access fault after successful translation.

### Q1108. First timer wake and mixed split-load completion

The serial roster build passed all 2494 proof sources and the audit
covered 505 touched proof sources. When only MTIE is enabled, the
first sampled CLINT comparison that asserts the timer interrupt now
determines the exact finite shared schedule with one idle per earlier
sample and a final wake. The proof gives the step numbers, clock
samples and slot 16 safety. The compressed translated W8 load has the full round
for a low CLINT read followed by a high RAM read, and the ordinary
form records the single device transaction in its complete
observation. Both ordinary and compressed successful two-CLINT loads
and high translation faults now project to the common source-labelled
relation. The generated high RAM store fragment is also checked after
a committed low CLINT write.

### Q1109–Q1110. Safe typed TOR replay and translated store composition

The serial roster build passed all 2503 proof sources and the audit
covered 517 touched proof sources. The cold-reset TOR schedule gives
the six exact typed outcomes, slot 16-safe events on each round and the
final slot 16 guard. Its six observed instruction forms supply fetch-only
source rounds with empty MMIO projections, using the original observed
interfaces as wrappers. The full reset composition with the empty
device projection is in targeted checking.

Ordinary and compressed CLINT-to-RAM split loads now match exact source
observations and compose with reset replay. A shared generated word-pair
load composition admits a RAM first read followed by a device read after
the second translation. Both successful translated CLINT writes now
compose through the two actual walks with their exact ordered device
transactions. The translated mixed store also composes a committed
CLINT write with a later RAM write. The ordinary and compressed
instruction round wrappers for these store results are queued.

### Q1111. General WFI wake and two successful translated device stores

The serial roster build passed all 2517 proof sources and the audit
covered 531 touched proof sources. The first nonzero pending
interrupt sample now determines the exact WFI idle prefix and final wake
for the full enabled interrupt mask. Each round preserves the slot 16
guard, and the proof gives the sampled clocks and step numbers.

Ordinary and compressed W8 stores that complete both CLINT fragments
have exact generated rounds and source observations. The observations
preserve both writes in order through the two page-table walks. The
reverse mixed load establishes the ordered physical effects of a low RAM
read followed by a high CLINT read from two actual page-table walks.
The ordinary and compressed mixed-load rounds are checked, and the
ordinary observation records the high CLINT read. The compressed
observation and joint reset replay are in follow-up checking. When
translation succeeds but the high word access faults after the low
CLINT write, both generated instruction rounds are checked and the
compressed form has a complete source-matched observation.

### Q1112. Cold-reset TOR replay with empty device observations

The serial roster build passed all 2528 proof sources and the audit
covered 542 touched proof sources. The six cold-reset TOR rounds
have five exact retirements and the exact User illegal-instruction trap.
All six rounds have an empty source MMIO projection, and the final RAM
is the original reset image. The generic fetch-only schedule carries
these conclusions from each exact instruction phase. Labelled source and
generated schedules can now be appended at a checked common boundary.

The reverse mixed split load records the single CLINT read after the
low RAM read in both ordinary and compressed instruction rounds. Its
shared matcher supports source-labelled replay from reset.
A shared two-walk load proof preserves the completed low CLINT read
when the high word access faults. The high RAM protection and missing
PMA branches instantiate that proof in the next batch.

A shared two-word store round abstracts the successful ordinary split
store after fetch. A mixed-store drain lemma maps committed device
transactions and the remaining RAM update through the source silent
system steps.
Both ordinary and compressed high word fault observations now preserve
the completed low CLINT write and the exact virtual trap address.

### Q1113. WFI compare deadline, finite execution budget and boot prefix

The serial roster build passed all 2542 proof sources and the audit
covered 556 touched proof sources. The first possible CLINT timer
wake is derived from the unsigned counter and compare registers. An
already-expired comparison wakes on the first sample. A future comparison
wakes after precisely the counter difference, with no overflow before
that sample. The matched schedule accounts for every clock advance and
preserves ROM and RAM.

For any quiet pending-mask interval the exact schedule exhausts its
execution budget with idle labels and the corresponding waiting Hart
state. With a first pending sample, the exact schedule uses the smaller
of the budget and the first wake length. A certified boot prefix can now
be followed by the timer wake while retaining every source and generated
outcome, the sampled clocks and slot 16 safety.

The six checked TOR phases can be combined with any existing exact
board matcher while giving an empty MMIO observation for the added
rounds. For split loads, two actual page-table walks now connect a
completed low CLINT read to a high RAM PMP rejection or to a missing
high PMA mapping. Both branches retain the low device observation and
the high virtual fault address.

The ordinary and compressed split-load and split-store trap rounds now
share checked high-fragment access fault proofs. The reverse RAM-to-CLINT
store has a checked source execution theorem that records both effects in
order.

### Q1114. WFI timer entry and translated split-access replay

The serial roster build passed all 2550 proof sources and the audit
covered 564 touched proof sources. An actual WFI fetch and entry
can now run through to the first machine-timer wake with exact round
labels, clocks, and final memory. With only supervisor timer interrupts
enabled, the wait ends at the first qualifying STIMECMP sample. With
both timers enabled, the first pending sample is the earlier of the
unsigned CLINT and supervisor comparisons.

Ordinary and compressed doubleword loads now have exact observed traps
after a successful low CLINT request and a high page whose physical
access is rejected by PMP or has no PMA mapping. The new reset replay
preserves the successful low device request, the high virtual fault
address, and the slot 16 certificate. A separate reset matcher combines
twelve ordinary and compressed split-store observations with the
existing labelled memory and CSR rounds.

### Q1115. Exact architectural endpoints for WFI

The serial roster build passed all 2561 proof sources and the audit
covered 575 touched proof sources. A waiting schedule that ends
with a wake now determines the complete Hart endpoint. The wake advances
the PC by four bytes, increments minstret once subject to its inhibit
bit, and advances mcycle once per waiting or waking round subject to its
inhibit bit. An idle-only schedule gives the corresponding iterated Hart
state. The machine compare theorem includes these facts and the exact
CLINT, RAM, and ROM endpoints. A certified boot prefix also composes with
a budgeted WFI suffix, retaining the ordered observations and each
sampled clock.

The reverse split load now has actual paired page-table walks, a
checked instruction body, ordinary and compressed trap observations,
and source-labelled replay from reset. It retains the completed low
RAM read when the high CLINT request is rejected by PMP or by the
device. The SIG version register also has a checked source bus read
with exact ordered traffic after translation.

The high store fragment now has a checked PMA classification for its
page-aligned physical address, including the fixed SIG version address
and the permitted CLINT word.

### Q1116. Budgeted WFI endpoints and CLINT rollover

The serial roster build passed all 2573 proof sources and the audit
covered 587 touched proof sources. The finite-budget waiting
schedule determines its complete Hart endpoint in both cases. If the
budget runs out, the endpoint is the Hart after the idle rounds. If the
first pending sample is reached, the endpoint additionally retires WFI.
In both cases the theorem gives the exact final CLINT state and
preserves the original RAM and ROM. With both machine and supervisor
timers enabled, the shorter compare deadline sets the waiting budget
threshold.

The timer sample that wakes a Hart is the unsigned maximum of the
starting counter and the compare register. The next sample increments
that value modulo 2^64. MTIP stays asserted when that increment does
not wrap. At rollover the next sample asserts MTIP exactly when the
compare register is zero.

The supervisor-only budget also has the same exact architectural and
physical endpoints. A certified boot prefix can be followed by the
actual WFI instruction, the finite idle interval and the machine timer
wake in a single labelled execution with a shared set of sampled clock
inputs and slot 16 certificates.

The checked MMIO replay witness also yields a fetch-only prefix with
one empty MMIO observation per prefix round. The same witness gives the
entire suffix observation list. On the translated-load side, a checked
source read at the Boot ROM aperture returns the exact little-endian
word and preserves RAM. The exact high-page geometry classifies the
fixed SIG version address after a second translation.

The reverse translated store follows both actual page-table walks,
commits the first RAM fragment, and preserves the exact traffic and
state of the high CLINT write. A separate source result accounts for
the committed RAM fragment when the high CLINT request is rejected.
The low store fragment also has an exact page-end PMA classification.

### Q1117. Post-wake interrupt selection and TOR schedule composition

The serial roster build passed all 2590 proof sources and the audit
covered 604 touched proof sources. The machine-timer selection
after WFI now follows the exact CLINT reading on the first active
round. With MTIE and global MIE enabled and machine timer delegation
clear, the next round selects MTI precisely when the incremented
counter still meets the compare. The no-wrap and rollover corollaries
give the concrete selection in each case, including a zero compare at
rollover. Appending a round to any exact waiting schedule also yields
its exact sampled time from the initial CLINT state.

The generated TOR MMIO replay now composes from separate certified
prefix and trap witnesses. The abstract composition retains the
retired instruction and fetch-fault outcomes, the ordered source
observations, and the final board boundary. A separate theorem appends
a certified continuation and preserves the empty MMIO prefix.

The translated device checks now relate the fixed SIG version register
and the Boot ROM aperture to their actual generated word reads. A
separate high-page result covers a physically aligned word whose PMA
mapping allows the request and whose PMP check rejects it.

Ordinary and compressed translated CLINT paths share a source-labelled
reset matcher with the legacy memory and CSR rounds, including the
reverse load success and fault paths. A first CLINT store fragment of
3, 5, 6, or 7 bytes now has the exact generated address and protection
checks, including an actual first translation. The high SIG word of a
split store has exact source and generated routes, with a separate
physical PMP rejection result and a checked paired translation for
the successful device route.

### Q1118. Exact WFI wake and subsequent interrupt

The serial roster build passed all 2604 proof sources and the audit
covered 618 touched proof sources. A machine-timer wait and
wake can now be followed by the actual generated interrupt handler.
This proof gives a single Sail schedule with matching source labels,
contiguous step numbers, and the final exact board boundary.
The general source-labelled schedule now projects directly to a silent
schedule in the relaxed board.

In supervisor mode with Sstc enabled, STIE as the only local interrupt
enable, SIE enabled, and STI delegated, the first active round after
WFI selects STI exactly when its next CLINT time still meets STIMECMP.
The comparison accounts for the 64-bit timer wrap.

If the translated high fragment is accepted by the CLINT native
decoder, the original scalar operation has width eight and the page
plan consists of two four-byte fragments. The accepted address is
the machine software-interrupt register or a permitted machine timer
compare register.

Ordinary and compressed translated stores with a first CLINT fragment
of 3, 5, 6, or 7 bytes now have exact observed traps after the first
actual translation. Their observations retain the first-fragment
fault and have an empty device projection. The high store fragment
also has an exact PMA classification for its actual translated
address and arbitrary page-fragment length.

The ordinary and compressed CLINT-to-SIG split store rounds now have
exact observations. They keep the successful low CLINT request, the
high SIG version-register write and its response, and the final board
relation with both translated pieces accounted for.

The generated TOR MMIO prefix now has exact outcomes and source
observations for the retired setup instructions and last-instruction
fetch fault.

### Q1119. Comparator-driven replay and translated device rounds

The serial roster build passed all 2628 proof sources and the audit
covered 642 touched proof sources.

Starting from a waiting Hart at the exact board boundary, a compare
deadline now yields matching Sail and source schedules through the first
wake and the actual machine or delegated supervisor timer trap. The
clock samples include the trap round. In the machine case the schedule
also gives the exact step numbers, and the trap endpoint updates
MEPC, MCAUSE, MTVAL and PC. Finite wait budgets give exact inhibit-aware
counter deltas. The machine trap adds a cycle when CY is clear and
leaves the retired-instruction count at the value established by WFI.

The ordinary and compressed CLINT-to-SIG split load observations now
compose through the actual pair of Sv39 translations, preserving the
ordered low and high device observations. Their typed input replay
can share an exact source-labelled schedule. A PMA-admitted four-byte
high fragment at any supported physical region may fail its actual
PMP check after the successful low CLINT fragment. The checked Boot ROM adapter covers native and
nonstandard fragment reads. A Boot ROM low word followed by a native
CLINT high word now has a composed source and Sail execution through
the two actual translations.

The reverse RAM-to-CLINT split store has ordinary and compressed
whole-round execution proofs, and the ordinary instruction has an
exact observation. The actual paired translation also composes through
the reverse device fault and through a high RAM PMP rejection after a
low CLINT store. Ordinary and compressed nonstandard first-fragment
store faults, and successful CLINT-to-SIG split stores, now have exact
source-labelled replay adapters.

### Q1120. Exact labelled safety and reverse ROM-to-CLINT replay

The serial roster build passed all 2,648 proof sources and the audit
covered 662 touched proof sources.

For any covered exact-board Sail schedule from reset, the matcher
now transfers a relaxed-board safety property that can refer to
the final physical memory and the full source observation sequence.
Each architectural label is the one forced by the supplied Sail
schedule, and the paired device observations remain available to the
property.

The delegated supervisor timer trap after WFI has the exact SEPC,
SCAUSE, STVAL and vector PC. An interrupt trap in either privilege
path preserves the inhibit register and adds an enabled cycle
without incrementing the retired-instruction counter. This gives
the total counter deltas for a checked wait, wake and interrupt.

An outcome certificate for a real mixed suffix can be appended at
the matching Sail prefix endpoint. Outcome uniqueness identifies
the architectural labels of that suffix in the source-labelled
replay.

The ROM-to-CLINT split load now has ordinary and compressed
observed rounds and the typed exact source-labelled replay.
The reverse CLINT-to-ROM case has an exact source and generated
execution through both actual translations. The checked physical
read adapter now composes native and nonstandard ROM chunks, and
its source device projection is empty.

The ordinary and compressed RAM-to-CLINT stores now expose
the paired source outcome and device observation. The successful
RAM-to-SIG split store has both its source execution and its
generated execution through the actual pair of Sv39 translations.
For CLINT-to-SIG, ordinary and compressed stores preserve the
accepted CLINT write when the high SIG fragment is PMP-denied
and report the high virtual fault address. The generated
high-fragment PMA fault also carries the two actual translations.

### Q1121. Concrete TOR suffix certificates and WFI entry-to-trap replay

The serial roster build passed all 2,679 proof sources and the audit
covered 693 touched proof sources.

A checked boot prefix can be followed by actual WFI entry,
the first machine-timer wake, and the actual interrupt handler.
The composed Sail schedule retains all prefix labels and adds
the entry, wait, wake and trap labels. The paired source observations
retain the WFI fetch trace and the endpoint remains in the exact
board relation. The proof records both step numbers and clock
samples across the join and supplies relaxed-board reachability.

The concrete six-round reset TOR prefix has a checked standalone
certificate. It composes with the fetch-only and typed mixed suffix
replays. The resulting proofs carry the exact architectural labels,
the empty prefix MMIO projection, final RAM agreement, a final
slot 16 guard, and slot 16 safety for every event in the same execution.

Ordinary and compressed CLINT-to-ROM split loads have checked
source observations and typed source-labelled replay through
the actual Sv39 walk pair. For arbitrary split lengths, the high
load fragment has a checked PMA classification and an access-fault
composition after a successful low fragment.
For a successful low ROM fragment followed by a rejected high
CLINT fragment, the ordinary and compressed load rounds keep the
low data read, expose the high virtual fault address and record
the rejected device request when one was issued. Their combined
typed replay uses the same source-labelled schedule.

Ordinary and compressed CLINT stores preserve the committed
low write when the high fragment fails its PMA check or its RAM
PMP check. Both branch pairs now have exact round and source
observation proofs. The high SIG store cases classify the
requested width and accepted shape. A generic ordinary split
store round accepts an exact high-device callback after an
already-committed low RAM write.
The reverse RAM-to-SIG high-PMP case now has the checked source
and generated executions through both actual walks. The ordinary
RAM-to-CLINT high device-fault round preserves the low RAM
write, the ordered source trace and the high virtual fault address.

### Q1122. Certified forced WFI exit and checked trap target

The serial roster build passed all 2,698 proof sources and the audit
covered 712 touched proof sources.

A checked unforced waiting prefix can be followed by the explicit
Supervisor WFI exit input. With TW set and no pending enabled interrupt
at that sample, the paired architectural result is the illegal-instruction
trap for the WFI encoding. The schedule carries exact clock samples,
the same labelled architectural result on both sides, the final
register relation, the full safe Sail trace and the final slot 16 guard.

For ordinary Machine and Supervisor illegal-instruction handlers,
the selected trap-vector address is the actual next-PC. A checked
nonretiring macro step commits that PC, retains the handler's
retired-instruction counter, and identifies the physical memory
endpoint.

Ordinary and compressed CLINT-to-RAM split stores keep the accepted
low device write and record the high RAM update in the exact generated
round and source observation. The successful reverse-direction
RAM-to-SIG cases expose both the committed RAM prefix and the exact
accepted device request. A generic ordinary split store proves the
round with a high data fault after a committed low RAM write. The
narrow high SIG device rejection has an exact source proof through the
low PMP-permitted RAM store and the high walk.

Successful read ranges can be composed at an arbitrary split point.
The translated RAM adapter covers native and nonnative read widths
with the same exact source data and transaction trace.

### Q1123. Selected interrupt certificates and exact prefix safety

The serial roster build passed all 2,708 proof sources and the audit
covered 722 touched proof sources.

For a waiting schedule that reaches an active boundary, the actual
selected interrupt can follow the checked wake. The Sail schedule
records the selected trap outcome, all generated events satisfy the
slot 16 predicate, and the final boundary retains the guard.

A single exact source-labelled replay realizes every prefix of the same
Sail schedule. At each prefix it supplies the exact intermediate
registers and physical memory, the corresponding prefix of the source
observations, and reachability in the relaxed board. The certified
form also supplies full-run slot 16 event safety and the final guard.
The invariant transfer applies to schedules covered by the supplied
source-labelled matcher.

Both real Sv39 translations can be composed generically when they
succeed. For a routed boot ROM read, the generated physical guard
checks the permitted access without emitting a device transaction.
The ordinary illegal-instruction handler preserves `minstret` on both
the Machine and Supervisor trap paths.

The checked store cases include the compressed RAM-to-CLINT device
fault and the compressed generic high-fragment fault after a committed
RAM prefix. The ordinary and compressed CLINT-to-RAM success cases
now have a common exact source replay. The narrow high SIG rejection
also has checked generated write-enable, value and active fault proofs.

### Q1124. Clocked timer selection and translated store replay

The serial roster build passed all 2723 proof sources and the audit
covered 737 touched proof sources.

For a waiting Supervisor hart with both timer sources enabled, the
post-wake sample selects an eligible nondelegated machine timer before
the delegated supervisor timer. The active sample has a closed form in
the initial clock and the earlier compare value, with 64-bit wrap. A
selected interrupt can follow the same waiting trace as a checked
Sail trap round and source-labelled execution. The combined run retains
the exact clock samples, final board relation, slot 16 guard and trace
safety for every Sail event.

A generated schedule can be split at any number of rounds, preserving
its labels on both sides at a shared register and memory boundary.
Fixed macro inputs determine the entire generated sequence of
boundaries, physical memory endpoints, event traces and architectural
labels.

The boot ROM PMP fault source reads the real allowed prefix and produces
no device traffic. Ordinary and compressed RAM-to-SIG cases now have
a common exact source replay for both accepted stores and high-fragment
PMP faults. The unified partial store-fault replay covers all six
ordinary and compressed protection branches after a committed low
fragment. The narrow-width SIG rejection is derived directly from the
high-fragment geometry and PMP permissions. The high-fragment
classifier identifies the accepted word shape or the exact rejection
branch.

### Q1125. Exact schedule cuts and the reset TOR trap boundary

The serial roster build passed all 2737 proof sources and the audit
covered 751 touched proof sources.

A cut of an exact generated schedule identifies the same register and
physical memory boundary in both segments. The source-labelled matcher
replays both segments through a shared source boundary and preserves the
labels and relaxed-board reachability. An already matched MMIO schedule
can be cut at any round count with its observations in the original order
on both sides. At a quiet active boundary, the actual Sail MIP update and
interrupt dispatch leave the hart active with its selected translation
cache and Sv39 controls intact. The dual-timer selection theorem chooses
the eligible machine timer or the delegated supervisor timer at the
first active sample when the clock does not wrap.

The concrete six-round TOR reset trace now exposes the final User CSR
denial observations and the generated trap endpoint. The exact fetch-only
replay keeps the final source and Sail boundary relation. The updated TOR
lemmas retain the previous replay entry points.

The real Sv39 ROM load covers arbitrary successful read ranges and PMP
faults after an allowed ROM prefix. Both sides preserve the exact virtual
fault address and exclude device requests along that physical range. ROM
read permissions also establish PMA containment and address legitimacy.
The ordinary and compressed RAM-to-CLINT store faults now share an exact
source replay that preserves the committed low RAM fragment. The unified
translated CLINT replay combines the checked read and write directions and
can start at the exact reset boundary.

### Q1126. Timer rollover and safety at an exact MMIO cut

The serial roster build passed all 2747 proof sources and the audit
covered 761 touched proof sources.

A waiting hart can wake at the final clock tick and reach an active Sail
dispatch with no selected interrupt. This case has positive compare
values, an exact singleton wake schedule, a post-wake clock value of
zero, and the same selected translation cache and Sv39 controls at the
active sample. When the clock does not wrap, the selected timer now
determines a checked generated trap round directly, with matching
source labels, all clock samples, the final board boundary and the PMP
trace certificate.

For an explicitly forced WFI exit after a finite quiet prefix, the
synchronous illegal-instruction trap preserves `minstret`. The count of
`mcycle` increments includes the trap round when its inhibit bit is clear.
The source endpoint records the selected trap vector and the corresponding
Supervisor or Machine EPC, cause and tval. The matching Sail boundary
projects the same PC and counters.

A certified exact MMIO schedule can replay from any related boundary.
Its cut preserves source observations in order, relaxed reachability for
both segments, event safety on both sides and the PMP slot 16 guard at
the shared generated boundary.

The translated RAM PMP fault proof covers an arbitrary supported read
range and matches the allowed prefix before denial. Ordinary and
compressed split stores now preserve an arbitrary supported committed
low RAM fragment when the high fragment traps. The high address reported
by the trap remains explicit.

### Q1127. Matched source segments and generated trap endpoints

The serial roster build passed all 2760 proof sources and the audit
covered 774 touched proof sources.

An exact certified MMIO schedule now yields two source executions at a
chosen generated cut, with the same intermediate related state, ordered
MMIO projections and exact physical memory. Each segment carries the
slot 16 event certificate. A single indexed matcher admits traces
combining ordinary memory, CSR and MMIO, the TOR boot phases, translated
CLINT, ROM-to-CLINT load faults, nonstandard CLINT stores and stores
from CLINT to SIG.

The forced WFI replay exposes the generated PC, `minstret` and
`mcycle` at the final trap alongside the per-round source inputs and
trace certificate. After a rollover wake followed by a quiet active
sample, a supplied fetch-failure callback propagates its typed context
through the generated active macro.

The TOR cold-boot endpoint now exposes the final source state and the
fetch-only cut preserves its exact relation. The Machine illegal trap
proof projects EPC, cause and tval. The translated SIG load fault has
checked MMIO and physical components for short high fragments, and the
RAM/ROM selector classifies arbitrary supported physical read ranges.
The native high SIG PMP denial passes through the actual virtual store
path.

### Q1128. Sampled dispatch, TOR trap counts and split RAM/ROM reads

The serial roster build passed all 2770 proof sources and the audit
covered 784 touched proof sources.

For every selectable source interrupt, actual Sail `update_mip` and
dispatch agree on the interrupt and target privilege at the sampled
boundary. The same boundary retains the related hart, the selected
translation cache and the Sv39 controls. At clock rollover, a zero
Machine compare selects the Machine timer. When only the Supervisor
compare is zero, the Supervisor timer is selected. Both selected cases
have a checked wake and generated trap with the exact source schedule.

The concrete TOR reset certificate now compares the source retirement
counter immediately before and after the sixth round. The final trap
preserves the count and agrees with the Sail counter. The same source
partition has an empty MMIO projection.

Two actual Sv39 walks support a split doubleword read whose physical
fragments may independently lie in RAM or boot ROM. The generated body,
base and compressed observed rounds, and their shared reset replay
are checked. For high SIG stores, the actual split PMP plan identifies
the permitted prefix and first denied check. The nonstandard physical
write also identifies the first rejected byte request.

### Q1129. Fixed-run replay and translated read faults

The serial roster build passed all 2784 proof sources. The audit covered
798 touched proof sources.

Generic local forward and backward simulation rules lift to ordered
replay over a fixed list of round inputs. Exact clocked source schedules
carry the board inputs and architectural labels for each round. Given an
actual Sail execution on those inputs, replay relates its actual
endpoint to the source endpoint. A fixed WFI schedule carries the PMP
trace and memory equality. Safety predicates on the relaxed machine
transfer at any related boundary along a matching schedule.

For split reads, three fault cases now derive from the actual two-walk
path. The high fragment can fail physical memory attributes, the second
translation can fault, or the high RAM/ROM fragment can fail PMP.
Generated read bodies are checked for the high physical attribute and
PMP faults. The short high SIG read is checked at the source and virtual
access boundaries. High SIG stores have checked dispatch geometry and
the typed payload of a rejected native write.

### Q1130. Reachable timer traps and the combined split-read replay

The 22 targeted successes extend the roster to 2806 proof sources.
The Q1131 serial build checked the combined roster.

Sampled Sail time and the corresponding board IRQ lines determine the
canonical per-round input. The actual generated active round either
takes the selected interrupt or reports a typed fetch failure or
execution. Exact clocked replay covers the modular source cases and the
mixed RAM/ROM split reads. A reset-reachable dual-timer WFI path now
derives the trap-vector, EPC and status premises for the first selected
timer from reachability. Full-mask ordinary FENCE decodes on both sides
and its generated execute path emits the read/write barrier.

The concrete six-round TOR reset execution now exposes the Machine
trap CSRs in Sail. The generic Machine PMP denial and delegated
Supervisor illegal-instruction cases project EPC, cause and tval.
Ordinary and compressed split reads have typed observers and reset
replay for high protection and second-translation faults. One replay
domain combines these with successful RAM/ROM fragments. For high SIG
stores, the nonstandard virtual path and the exact virtual fault
address of the first denied byte are checked.

### Q1131. Fixed-run outcomes, relaxed transactions, and the TOR cut

Fifteen further targeted successes were integrated. The serial full
roster and source audit passed with 2821 proof sources and 835 touched
sources. The build reused 287 timestamp-stale objects after checking the
Rocq library digests, local dependency graph, and source freshness.

Two matched source schedules with the same boundary and inputs agree
on the labels and share an exact Sail endpoint. A generic forward rule
uses backward matching, source determinacy, and existence of a typed
Sail run on admissible inputs. The fixed generated active interrupt
round now identifies its interrupt and target privilege directly.
Supervisor and User Bare fetch of a four-byte word covers both an
aligned read and a split halfword pair.

Clocked replay from an actual covered Sail schedule derives architectural
labels and source observations. The relaxed replay preserves the
structured source macro, its ordered bus transactions, and the
post-eviction hart and bus states. A cut at a concrete Sail boundary
relates the source prefix and suffix with the same clock inputs.
From a reachable WFI boundary, consecutive samples at maximum time
and zero now produce a checked wake and selected timer trap.

The concrete six-round TOR reset run ends at the same labelled Machine
illegal-instruction boundary, with cause 2, EPC 0x80001000, tval
0x3a002073, unchanged retirement count and RAM, and empty projected
MMIO. The translated SIG proofs check a word-load PMP denial, a
rejected split store, a physical split-store PMP denial, and the
actual two-walk native-high store PMP-denial body.

### Q1132. Exact full-mask FENCE and fixed-run cuts

The serial Q1132 build checked 2,840 proof files after integrating 19 targeted
modules. The source audit covered 854 touched proof files.

- A fetched ordinary `fence iorw, iorw` retires through both exact board models.
  The proof includes cache effects, the board clock, and the next related boundary.
- The clocked covered domain includes this fence and the covered split RAM, ROM,
  protection, and second-translation cases. A fixed Sail run can be cut at an
  arbitrary round boundary and replayed as two relaxed traces with a shared
  related boundary and the original typed outcome sequence.
- Reachable active dispatch has typed outcomes. Covered normal and split
  PMP-denied Sail fetches give the final machine or supervisor trap CSRs.
- Translated low-RAM/high-SIG stores with split virtual PMP denial,
  nonstandard PMA rejection, and native PMP denial have checked walk and
  normal/compressed source-labelled replay results.

### Q1133. Ordinary FENCE masks, observation safety, and translated SIG loads

The serial Q1133 build checked 2,853 proof files after integrating 13 targeted
modules. The source audit covered 867 touched proof files.

- Both decoders agree on all 256 pairs of predecessor and successor masks
  for ordinary FENCE with zero register fields.
- A per-round relaxed trace invariant lifts to every source observation and
  the corresponding typed outcomes of the actual Sail run.
- Source-side PMP-denied normal and split fetches give the trap PC, machine
  or supervisor CSRs, counter update, and original RAM.
- The translated RAM/ROM-low and SIG-high load fault proof starts from
  actual page-table walks and reaches ordinary and compressed observers and
  a source-labelled reset replay.
- The range protection classifier and the SIG native store decode lemmas
  were checked. The unfinished register-sampled, generic FENCE retirement,
  and additional translated access targets were queued for Q1134.

### Q1134. Actual ordinary FENCE rounds and paired PMP-denial trap state

The serial Q1134 checkpoint checked 2,867 proof files after integrating 14
targeted modules. The source audit covered 881 touched proof files.

- The exact FENCE retirement proof accepts a shared fetch and generated
  execution certificate. All 256 pairs of ordinary masks now have a matched
  actual Sail macro and source-labelled round.
- A fixed PMP-denied normal or split fetch constructs the matching source
  round and relates both models' machine or supervisor trap CSRs, final PC,
  RAM, and counters. The round has no MMIO and preserves slot 16 safety.
- Both translated RAM/ROM-low and SIG-high version reads reach the successful
  device effect through actual walks. The separate translated RAM/ROM-low
  and CLINT-high load fault walks and their classifier are checked.
- The generic two-range memory-load bodies and ordinary/compressed rounds
  are checked. The translated RAM-low and SIG-high device-rejected stores
  reach their actual Sail and source faults for native and split high widths.

### Q1135. Register sampling, exact FENCE modes, and extended actual runs

The serial Q1135 checkpoint checked 2,887 proof files after integrating 20
targeted modules. The source audit covered 901 touched proof files.

- The canonical macro input is read from the Sail registers at every actual
  boundary. Machine software pending combines CLINT and SIG, machine timer
  pending uses the sampled `mtimecmp` and `mtime`, and the other interrupt
  lines come from SIG. The input agrees with the related source board.
  Register sampling preserves the generated run and its typed outcomes.
- The register-sampled schedule returns the clocked source schedule, the
  transaction-preserving relaxed schedule, and the related final state.
  The extended board matcher includes selected IRQ, wait and fetch-fault
  cases, the existing labelled instruction and memory/CSR matrix, and the
  checked translated MMIO faults.
- Actual FENCE decoding and retirement agree for all 4,096 combinations of
  mode, predecessor and successor with both register fields zero. The
  `0x8330000f` encoding uses the separately proved FENCE.TSO body.
- The actual ordinary and compressed RAM/ROM-low to SIG-high load successes
  and their reset replay are checked. The width-generic ordinary and
  compressed RAM/ROM split-load successes reach the common reset replay.
  The high CLINT fault body, generic checked MMIO store at a translated
  physical address, and SIG aligned walk/store leaves also passed.
- The exact TOR label, first-range PMA/PMP source wrappers, high CLINT
  cache-frame adaptation, and remaining aligned SIG store integrations
  continue in Q1136.

### Q1136. Cuts, safety, and exact TOR and translated-fault round witnesses

The serial Q1136 checkpoint checked 2,906 proof files after integrating 19
targeted modules. The source audit covered 920 touched proof files.

- Register-sampled exact and relaxed replay reaches the same Sail boundary
  at an arbitrary schedule cut and reproduces both segments. The sampler
  commutes with the prefix and suffix. The relaxed invariant transfers to
  the observed architectural labels.
- The extended board replay starts from the exact cold reset. It accepts a
  supplied list of actual Sail observations, with the source labels proved
  equal to that list. Original inputs with the same Sail run controls give
  identical generated rounds and endpoints. Pointwise always-ticking
  policies also preserve the actual runs and labels.
- Normal and split privilege-denied PMP fetches now have a single theorem
  relating the actual Sail label to the source trap CSR values and the
  instruction word at the original RAM PC. The before-instruction register
  matcher accepts the checked TOR fetch classes.
- The first-range PMA and PMP fault paths construct their source transition
  and pair it with the actual translation and physical effects. The
  width-generic translated range access-fault bodies and ordinary and
  compressed rounds passed. The checked split geometry excludes native
  device requests for the specified subword cuts.
- The SIG platform write's actual generated effect and translated virtual
  step passed, as did the separate version-register fault source and walk.
  The SIG store board round and the high CLINT fault observations continue
  in Q1137.

### Q1137. Register replay data, reset TOR and translated device rounds

The serial Q1137 checkpoint checked 2,916 proof files after integrating 10
targets. The audit covered 930 touched sources across that roster.

- `ScalarAccessExactBoardRegisterReplayData` ties the read-back schedule to the
  actual Sail rounds and their typed source observations, including the timer
  transactions and the relaxed board endpoint.
- `ScalarAccessExactBoardRegisterReplayTor` proves that a six-round cold-reset
  TOR program samples the register inputs and reaches the related endpoint.
  Five rounds retire and the last reports the original illegal instruction.
- The ordinary and compressed high-CLINT translated load-fault observations
  now feed source schedule replay. The accepted first-CLINT range theorem also
  exposes the supported request geometry from the translated walk.
- The translated SIG platform-store walk and source step, the hart frame and
  the generated execution across all 32 masks passed. Further SIG round and
  device-fault adapters continue in Q1138. The synchronized source schedule
  and FENCE.I decoder fields also continue in Q1138.

### Q1138. Synchronized witnesses and generated instruction observations

The serial Q1138 checkpoint checked 2,931 proof files after integrating 15
targets. The audit covered 945 touched sources across that roster.

- The synchronized register schedule records each original Sail macro, the
  corresponding sampled source macro, the typed and MMIO observations, and
  the related successor boundary. It projects to source and Sail outcome
  schedules and relaxed source execution. Its cut preserves the same
  source witnesses, and its safety theorem transfers round observations
  and boundary invariants.
- The register-sampled translated-load replay admits the existing board
  cases, TOR, arbitrary-width covered two-range RAM/ROM loads, and checked
  high-fragment SIG success and CLINT fault observations.
- A sampled prefix can end in an actual forced Supervisor WFI illegal
  instruction trap under the stated readiness premises. The final Sail
  label and hart agree with a source trap reproduced by paired relaxed
  steps under the same explicit WFI exit input.
- The FENCE.I decoder checks all 1,024 rs1/rd pairs with immediate zero,
  plus 64 immediate values with both register fields zero. The execution
  adapter remains in Q1139. Observed 32-bit illegal instructions have a
  typed matcher with the original word, and the fixed reserved word
  0x6b has checked source and Sail decoder results.
- The ordinary and compressed SIG version stores now have actual typed
  observations and a source matcher. The SIG platform store ordinary and
  compressed rounds and actual translated post-state passed. The platform
  observation adapters and additional translated faults continue in Q1139.

### Q1139. Observed cold-reset replay, split-load protection and SIG stores

The serial Q1139 checkpoint checked 2,956 proof files after integrating 25
targeted proofs. The audit covered 970 touched proof sources.

- Cold-reset synchronized register replay covers the TOR path, the covered
  translated split loads, and the checked FENCE.I field families. The FENCE.I
  observation proves the generated execution round and instruction-cache clear
  for 1,024 register-field pairs with immediate zero and the 64 immediate values
  from 0 to 63 with both register fields zero.
- The concrete reset image containing the reserved base instruction `0x6b`
  reaches an actual Sail illegal-instruction round. The observed unknown custom CSR
  read at `0x7ff` yields illegal instruction. Reset endpoint and synchronized
  replay proofs for the reserved instruction continue in Q1140.
- Width-parametric source matchers cover first-fragment PMA and PMP protection
  faults and high-fragment RAM/ROM protection faults for ordinary and compressed
  translated loads. The first-CLINT range classification also checked. Its
  observed execution and the combined split-load matcher continue in Q1140.
- Ordinary and compressed aligned SIG version store faults have an observed
  round and a common source replay matcher. The ordinary and compressed SIG+4
  platform store success observations feed the synchronized board overlay.
  Subsequent MIP and MSIP reads were checked. Arbitrary platform masks and active
  exit-wait control continue in Q1140.

### Q1140. Illegal-instruction replay and width-parametric split faults

The serial Q1140 checkpoint checked 2,978 proof files after integrating 22
targeted proofs. The audit covered 992 touched proof sources.

- The reserved base instruction `0x6b` has a source replay matcher, a
  slot 16 certificate, and a cold-reset trap endpoint that agrees on PC,
  `mepc`, `mcause`, `mtval`, and privilege. A register-sampled matcher
  unifies the admitted before-instruction illegal cases. The concrete
  reset schedule certificate continues in Q1141.
- The ordinary and compressed split-load proofs cover second-fragment
  translation faults at arbitrary widths and high-fragment CLINT and SIG
  faults at arbitrary widths. All three groups have observed execution
  proofs and source replay. The first- and second-fragment case
  classifications and the total, deterministic real-bus page-walk
  routing also checked.
- The real walk yields the high-SIG split-store device fault. Its
  observed execution adapters continue in Q1141. The aligned SIG replay
  matcher combines the checked version-store success, version-store
  fault, and platform-store success.
- First-fragment CLINT observation, arbitrary SIG+4 masks, active
  exit-wait replay, and the forced WFI device frame continue in Q1141.

### Q1141. Active exit-wait and translated trap replay

The serial Q1141 checkpoint checked 2,993 proof files after integrating 15
targeted proofs. The audit covered 1,007 touched proof sources.

- On the Sail side, active dispatch preserves the macro result, event trace
  and typed observation when the exit-wait flag changes. The handwritten
  source active labeled macro also admits either value of this flag.
- The handwritten decoder accepts the symbolic FENCE.I fields. Ordinary
  illegal traps have a generic actual-round replay and a singleton schedule
  adapter. The undefined custom CSR at `0x7ff` has an observed illegal trap
  with slot 16 and board memory preserved.
- Translated RAM outcomes and page-walk traps have source replay matchers.
  The aligned translated store PMP denial agrees in the source and Sail
  virtual access. The high-SIG fault of a RAM-to-SIG split store has ordinary
  and compressed observations, source replay and a marked MMIO adapter.

### Q1142. Active-exit schedules and split-read coverage

The serial Q1142 checkpoint checked 3,015 proof files after integrating 22
targeted proofs. The audit covered 1,029 touched proof sources.

- The synchronized register schedule accepts either exit-wait flag at an
  active boundary using the actual Sail interrupt update and status
  prefix. Its cold-reset theorem combines checked translated setup,
  illegal instructions, FENCE.I fields and translated SIG store cases.
  The source board also has a labeled active-exit equivalence. A separate
  Sail lemma preserves a macro execution when two clock policies agree at
  the actual waiting result.
- Handwritten FENCE.I decoding is characterized for all 32-bit words. Its
  generated-decoder correspondence uses the checked field families.
  The quiescent canonical reset fetch and sample construction also checked.
- The translated first-fragment CLINT fault now has an actual walk,
  ordinary and compressed trap observations and source replay. The
  split-read matcher combines the checked first- and second-fragment
  cases at all supported widths. The aligned SIG version load has
  successful and PMP-denied actual translation paths.
- The aligned store PMP denial has an actual translation proof. The
  translated SIG/CLINT matcher combines the checked aligned SIG cases
  and classified split stores with the translated CLINT replay.

### Q1143. Result-dependent clocking and actual reset traps

The serial Q1143 checkpoint checked 3,033 proof files after integrating 18
targeted proofs. The audit covered 1,047 touched proof sources.

- Synchronized register replay accepts varying clock policies with one
  tick at each actual waiting result. The combined cold-reset theorem
  includes the checked all-width split-read and translated CLINT/SIG
  matchers. A separate theorem transfers relaxed invariants to the
  architectural labels and corresponding source MMIO projections.
- Actual aligned cold-reset fetch and dispatch are certified. The
  concrete instruction `CSRRS x0, 0x7ff, x0` reaches the same trap
  boundary on both sides. Its trap value is `0x7ff02073`, and all Sail
  events preserve backing slot 16.
- Translated SIG version reads have complete ordinary and compressed
  success and PMP-denial observations and reset replay. A generic
  MMIO store fault at a translated address also checked.

### Q1144. Actual tick checks and forced WFI device state

The serial Q1144 checkpoint checked 3,052 proof files after integrating 19
targeted proofs. The audit covered 1,066 touched proof sources.

- The cold-reset replay uses a tick check for each actual Sail waiting result
  and allows either exit flag at active boundaries. A forced Supervisor TW WFI
  suffix has a paired source step, a Sail illegal-instruction label, related
  hart state and devices after the tick, preserved board controls and TLB,
  and slot-16 safety.
- The concrete reset word `0x0000006b` has an actual macro execution and
  register replay. The generic cold-reset illegal-instruction endpoint gives
  the resulting trap CSRs, Machine privilege and counter values.
- The generated SIG platform store accepts arbitrary payloads satisfying its
  checked masks. Virtual and actual page-walk theorems retain the internal
  SIG update. The aligned store PMP denial has both ordinary and compressed
  trap observations and source replay at arbitrary checked physical addresses.

### Q1145. Certified cold-reset replay and translated SIG platform access

The serial Q1145 checkpoint checked 3,066 proof files after integrating 14
targeted proofs. The audit covered 1,080 touched proof sources.

- A common cold-reset adapter replays a certified before-instruction phase
  and an actual labeled Sail round. Its checked two-encoding theorem takes
  arbitrary RAM whose reset fetch returns `0x0000006b` or `0x7ff02073`.
  It retains the original trap value, related source and Sail endpoints,
  and backing slot-16 safety.
- A translated SIG platform read goes from the actual page-table walk to
  ordinary and compressed observations and source replay. A SIG platform
  write with accepted masks has the same two observation forms and source
  replay, with its generated device update in the macro.
- The aligned store PMA denial source theorem preserves the walk prefix
  and can express denial at an arbitrary physical address.

### Q1146. Cold-reset safety and SIG split-load geometry

The serial Q1146 checkpoint checked 3,074 proof files after integrating eight
targeted proofs. The audit covered 1,088 touched proof sources.

- Cold-reset safety transfers a relaxed invariant to the actual Sail
  architectural labels and paired source MMIO projections with a clock
  check at each actual waiting result. A per-round slot-16 certificate
  gives event safety and preserves the guard at the actual endpoint.
- The concrete reset CSR trap has Machine privilege, PC zero,
  `mepc = 0x80000000`, `mcause = 2` and `mtval = 0x7ff02073`.
  Source and Sail preserve RAM and the retirement count.
- An aligned SIG device-denied load has a source replay. The checked
  split-load source and physical geometry preserve the successful word
  at SIG platform offset 4 and its following fault. The accepted SIG
  platform-write update has a generated MIP characterization and joins
  the certified translated device-store replay.


### Q1147. Symbolic decoding, WFI trap boundary and reset traces

The serial Q1147 checkpoint checked 3,088 proof files after integrating 14
new modules. The touched-source audit covered 1,102 files.

- `ScalarAccessBoardFenceIGeneratedPrefix` through
  `ScalarAccessBoardFenceIGeneratedPrefix352` skip the preceding generated
  candidates for every raw word with FENCE.I opcode and function bits.
- `ScalarAccessExactBoardWfiForcedTrapBoundary` reconstructs the full exact-board
  endpoint relation from the trap frames and sampled device state.
- `ScalarAccessExactBoardResetCertifiedActualTickSafety` derives actual-round
  trace safety, per-round slot 16 certificates and the endpoint guard for a
  certified reset schedule. `ScalarAccessExactBoardResetKnownIllegalTrace`
  instantiates the result for known illegal reset words.
- The translated SIG additions cover aligned aperture-load source cases, split
  first-register geometry and the aligned store device-denial source step.

### Q1148. Resumed checks for slot 16 and translated SIG edges

Ten modules passed individual `rocq c` checks under the 3,500,000 KiB
virtual-memory limit. The project list registers these modules together with
the two existing dependencies of
`ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadPmpBody`
(`...PmpVirtual` and `...PmpFromWalk`). The roster contains 3,128 proof
files, including entries inherited from the interrupted work.

- `ScalarAccessExactBoardAlignedRvcSlot16Trace` certifies aligned Bare RVC
  fetches. `ScalarAccessCompressedIllegalActiveSlot16Trace` certifies active
  illegal compressed execution, including the zero halfword.
  `ScalarAccessExactBoardCompressedZeroSlot16Trace` composes the zero
  halfword round certificate from phase witnesses. The concrete cold-reset
  trap and its replay composition still need an end-to-end check.
- `ScalarAccessDirectTranslationAlignmentEquality` factors out the alignment
  equality shared by the two translated SIG edge geometries.
  `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadPmaFaultFromWalk`
  pairs the lower-edge PMA denial after the first actual translation with
  the source load access fault and an empty MMIO projection. The upper-edge
  PMA fault body also checks.
- The existing `ScalarAccessBoardFenceIGeneratedDecode` checked again and
  gives symbolic decoding for the FENCE.I opcode and function bits with
  arbitrary reserved fields. The raw observed replay wrapper and concrete
  reset-compressed-zero trap hit the memory limit.

The serial roster check (`make -f Makefile.proofs -j1`, with verified
reuse of timestamp-stale objects) passed the previously blocked
`ScalarAccessBoardPagedBaseAlu` and stopped with out of memory while
compiling `ScalarAccessBoardExactPmaObservedFenceIRaw`. The roster audit
found no missing source files, duplicate entries or local dependencies
outside the roster. The audit of 55 modified or untracked proof sources found
no admitted proofs, new axiom or parameter declarations, or default tactic
timeout settings.

### Q1155. Raw FENCE.I macro and cold-reset slot-16 safety

- `ScalarAccessBoardFenceIRawExecute`, `ScalarAccessBoardFenceIRawActive`
  and `ScalarAccessBoardFenceIRawMacro` check for any word whose source
  decode is `I_FenceI`. The instruction execution emits exactly the Sail
  instruction barrier. The active and macro results use explicit physical
  fetch and scheduling phase premises. The macro observes `HRetired` when
  the initial hart is active. The serial build still exceeds the memory
  limit on the exact-board observed replay.
  `ScalarAccessBoardFenceIRawSource` and `ScalarAccessBoardFenceIRawPaired`
  check that actual source and Sail macro steps both retire with unchanged
  memory, given separate matching-word fetch and scheduling premises.
  `ScalarAccessBoardFenceIRawBareFetch` and `ScalarAccessBoardFenceIRawBarePaired`
  construct both fetches from the same Bare RAM word, derive the length
  bits from the raw decode and prove final PC agreement.
  `ScalarAccessBoardFenceIRawActiveSlot16` and `ScalarAccessBoardFenceIRawSlot16Round`
  certify the actual active run and full retired macro from slot-16-safe
  dispatch and instruction fetch witnesses.
- `ScalarAccessExactBoardResetCompressedZeroSlot16` builds the cold-reset
  round certificate from a zero first RAM halfword. Every actual Sail
  round from that reset state has a slot-16-safe trace and preserves the
  final slot-16 guard. `ScalarAccessExactBoardResetCompressedZeroPaired`
  constructs the actual source and Sail macro steps from that same reset
  RAM, with the same illegal-instruction label, unchanged memory, zero
  final PC, and agreement on `mepc`, `mcause`, and `mtval`. Every actual
  Sail macro from the same reset inputs has the same endpoint and trace.
- `ScalarAccessTranslatedSinglePageRange` characterizes when a successful
  direct translation fits in one physical page by the singleton virtual
  range plan. `Print Assumptions` reports that this theorem is closed
  under the global context. The Sail execution theorems use existing
  generated Sail and library assumptions.
- A raw word decoded as `FENCE.I` has low bits `11` and is
  non-compressed in Sail. The exact PMA retirement proof uses the concrete
  source fetch, RAM transactions, actual Sail fetch, and fetched register
  frame to establish matching retired macros and the final hart relation.
- The exact PMA fence endpoint proof restores the clocked board
  execution and invariant after the matching retirement, including the
  direct translation cache, reservation, interrupt state, and
  board control registers.
- `ScalarAccessExactBoardResetFenceIRawSource` checks the source round directly
  from cold reset and the first RAM word. It constructs both halfword reads
  and their RAM bus transactions, then proves a labeled retirement with
  unchanged RAM, an empty instruction cache, and the PC advanced by four.
- `ScalarAccessExactBoardResetAlignedFetch` constructs matching source and
  Sail fetches at the exact cold reset from the first aligned 32-bit RAM
  word. Both fetches use the reset address and leave RAM unchanged.
- `ScalarAccessBoardExactPmaFenceIRawRound` takes matching actual fetches
  and generated Sail decode and execute witnesses. It checks matching
  labeled retirement, a flushed source instruction cache, empty MMIO,
  and the clocked exact-board boundary. Every actual Sail macro from
  these inputs has the same wait flag, endpoint, memory, and trace.
- `ScalarAccessExactBoardResetFenceIPaired` constructs the cold-reset source
  and Sail retirement macros given the generated Sail decoder and executor
  witnesses and the aligned instruction word. It proves that both endpoints
  advance PC by four, flushes the source instruction cache, preserves RAM
  and the exact board boundary, and yields an empty MMIO projection. It also
  relates every actual Sail macro from those inputs to the same endpoint,
  wait flag, memory, trace and retirement label.
- `ScalarAccessObservedDispatchPrefix` derives the actual active-run step
  selected by a typed macro observation. This proof uses neither source
  fetch replay nor total fetch.
- `ScalarAccessActiveFetchForm` proves the fetch form and instruction bits
  of an actual Sail active run. `ScalarAccessObservedBaseFetchResult` uses
  this result and the observed dispatch prefix to identify the canonical
  fetch result as `F_Base raw` from a typed noncompressed execution.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadSource`
  proves source-side PMA denial at the first physical byte past SIG for
  each aligned scalar load width after a successful translation. The
  fault retains the virtual address and the post-walk TLB.
- `ScalarAccessBoardExactPmaRetiredBaseFetchFocused` uses the focused
  reachable data profile and typed base-fetch result without loading the
  observed trap fetch matcher or store-protection replay. The existing
  replay retains its original base-fetch theorem and module dependencies.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadFromWalk`
  pairs the source denial with the actual Sail translation and virtual
  load for all four aligned widths. It proves that the walk projects no
  MMIO and relates the post-walk TLB and registers.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadBody` and
  `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadMatched`
  lift the aligned SIG upper-edge denial to a complete source/Sail trap
  round. They preserve the source virtual fault address, carry an empty
  MMIO projection for the combined fetch and walk, and preserve the clocked
  exact-board boundary and controls. Determinism relates every actual Sail
  macro to the constructed trap endpoint. The eight-byte instruction
  uses the signed encoding.
- `ScalarAccessExactBoardResetAlignedFetchDomain` establishes the
  reset-specific paging, PMP, PMA and RAM preconditions for aligned fetch.
  `ScalarAccessExactBoardRamReadSlot16` proves that a served aligned
  physical fetch read has a slot 16-safe trace given source PMA permission.
- `ScalarAccessExactBoardResetAlignedFetchSlot16` constructs a slot 16-safe
  aligned base fetch at exact cold reset. Every actual fetch from the
  sampled reset state shares its trace and leaves registers and memory
  unchanged. The proof uses the shared physical instruction-read proof
  and the focused Bare translation proof.
- `ScalarAccessExactBoardResetDispatchSlot16` constructs the cold reset
  interrupt sample and dispatch traces, proves their slot 16 safety, and
  supplies the actual breakpoint reentrance run.
- `ScalarAccessExactBoardResetFenceISlot16` certifies every actual Sail
  macro from exact cold reset when the first RAM word decodes as FENCE.I.
  It derives slot 16 trace safety and the final slot 16 guard by composing
  the concrete interrupt, aligned fetch and retirement runs.
- `ScalarAccessExactBoardResetFenceIRawRetired` constructs the actual
  cold-reset Sail FENCE.I retirement from the source decode alone. The
  endpoint advances PC by four and preserves physical memory.
- `ScalarAccessExactBoardResetFenceIRawLeanPair` derives actual source and
  Sail FENCE.I retirement from the first RAM word's source decode. Both
  PCs advance by four, memory is unchanged and the source cache is flushed.
  The actual Sail trace is slot-16-safe, the final slot-16 guard holds, and
  every actual Sail macro from the same reset state shares the endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreSource`
  proves PMA denial for W1, W2, W4 and W8 after a successful translation to
  the first physical byte past SIG. The fault retains the source virtual
  address and post-walk TLB. The walk preserves memory and projects no MMIO.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreFromWalk`
  pairs the source denial with the actual Sail Sv39 walk and virtual store
  for all four aligned widths. Both sides preserve memory, the walk projects
  no MMIO, and the final Sail registers match the source's updated TLB.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreMatched`
  constructs both actual trap macros after a matched fetch. They report the
  same store-access fault at the original virtual address. Fetch and walk
  together project no MMIO, and the final clocked board relation and controls
  hold. Every actual Sail macro shares the constructed endpoint and trace.
- `ScalarAccessBoardExactPmaObservedFenceIRawFromDecode` recovers the
  actual reachable FENCE.I fetch from a typed retirement observation.
  Given generated Sail decode and execute witnesses, it restores the
  clocked PMM-disabled exact-board boundary, flushes the source instruction
  cache and relates the observed Sail endpoint to the constructed source step.
- `ScalarAccessBoardExactPmaFenceIRawRoundSlot16` lifts an actual FENCE.I
  trace safety certificate and the entry slot-16 guard to the final clocked
  boundary. It retains the source/Sail retirement agreement, unchanged
  memory, empty MMIO projection, and determinism of every actual Sail macro.
- `ScalarAccessExactBoardResetFenceIRawExactPair` proves the complete cold-reset
  exact-board FENCE.I round from the first source instruction's decoding.
  The source cache is flushed, both PCs advance by four, memory is unchanged,
  and the source bus trace projects no MMIO. The final clocked board relation
  and controls hold, and every actual Sail macro shares the retirement result,
  endpoint, and trace. The focused FENCE.I field decoder is checked separately.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedAlignedStoreMatched`
  connects an actual compressed fetch and explicit source/Sail decode and
  redirect witnesses to the exact store-access trap beyond the SIG aperture.
  The rounds preserve memory and controls, report the original virtual address,
  project no MMIO from fetch or walk, and fix every actual Sail macro endpoint.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadBody` adapts a successful
  Sv39 walk crossing the lower SIG boundary to a first-fragment PMA fault.
  The fault retains the original load address and the post-walk TLB, and the
  walk preserves memory with no MMIO projection.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadMatched` composes that
  first-fragment fault with a matched base fetch and clocked trap entry. The
  actual source and Sail runs agree on the original virtual address and fault
  cause. Memory is unchanged, fetch and walk project no MMIO, and all actual
  Sail runs share the same wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedAlignedLoadMatched`
  connects an actual compressed fetch and explicit source/Sail decode and
  redirect witnesses to the exact load-access trap beyond the SIG aperture.
  The rounds preserve memory and controls, report the original virtual address,
  project no MMIO from fetch or walk, and fix every actual Sail macro endpoint.
- `ScalarAccessBoardExactPmaCompressedTranslatedLoadAccessFaultReplay` shares
  compressed fetch, explicit decode and redirect, and clocked load-trap
  replay across both SIG edges. `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadMatched`
  applies it to the first-fragment PMA fault across the lower edge. Both
  actual macros report the original virtual address, preserve memory and
  controls, and project no MMIO from the fetch or walk. Every actual Sail
  macro shares the constructed wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreGeometry` derives the
  split plan and first-fragment PMA denial from the successful store address
  translation. `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreSource`
  uses that denial to construct the source store fault at the original virtual
  address with only the page walk's transactions and the updated TLB.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStorePmaFaultFromWalk`
  realizes the same first-fragment denial in Sail. The actual Sv39
  translation and virtual store preserve memory, and the fault retains the
  original virtual address. The proof relates the post-walk TLB and fault
  state and shows that the routed walk projects no MMIO.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreMatched` composes
  that fault with a matched base fetch and clocked trap entry. Both actual
  rounds report the same store access fault at the original virtual address.
  Memory and board controls are preserved, fetch and walk together project
  no MMIO, and all actual Sail runs share the wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreMatched`
  pairs the lower-edge first-fragment store denial with an actual compressed
  fetch and explicit source and Sail decode and execute-redirect witnesses.
  Both rounds fault at the original virtual address, preserve memory and
  board controls, and project no MMIO from the combined fetch and walk.
  Every actual Sail macro shares the constructed wait flag, endpoint and trace.
- `ScalarAccessExactBoardResetFenceISlot16Focused` checks the reset
  slot 16 round through the focused symbolic decoder and the active
  instruction trace certificate. The resulting corollary certifies every
  actual Sail run from the reset word and preserves the final slot 16 guard.
- `ScalarAccessExactBoardResetFenceIRawExactPairSlot16` combines the exact
  cold-reset FENCE.I round with slot 16 safety. The initial RAM word's source
  decode supplies both actual retirements, the clocked board boundary, and
  an empty MMIO projection. Every actual Sail round reaches the same
  endpoint with a safe trace and a final slot 16 guard.
- `ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused` and
  `ScalarAccessBoardExactPmaObservedNoncompressedTrapFetchFocused` recover
  matching source and Sail fetches from actual synchronous trap observations.
  The typed observation selects the instruction form and bits, and the
  canonical sampled fetch supplies the source cache and TLB witnesses.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadObservedCore`
  recovers the fetch from an actual compressed load trap and replays the
  lower SIG boundary crossing on both machines. It gives the trap at the
  original virtual address, empty MMIO, and a reachable exact final boundary
  with a coherent instruction cache and preserved PMM mode.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedLoadObservedCore`
  recovers the fetch from an actual compressed load trap and replays the
  aligned denial for a translation to `0x0C000020`. Both sides trap at the
  original virtual address. The replay has empty MMIO and preserves reachability,
  cache coherence and machine PMM at the exact final boundary.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreObservedCoreFocused`
  recovers an ordinary store's matched fetch from the actual Sail observation.
  The source store decode determines the raw encoding and 12-bit immediate.
  With the aligned SIG-edge walk and trap-frame premises it gives the same
  source trap, unchanged memory, empty MMIO, and an exact clocked endpoint
  preserving reachability, instruction-cache coherence, and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedStoreObservedCore`
  reconstructs the matched compressed fetch from the actual Sail observation.
  For an aligned translated store at physical address `0x0C000020`, it pairs
  the two access-fault rounds at the original virtual address, with unchanged
  memory, empty MMIO, and an exact clocked endpoint preserving reachability,
  cache coherence, and the machine PMM controls.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreObservedCore`
  recovers the compressed store fetch from the actual Sail observation and
  replays the lower SIG boundary crossing on both machines. It gives the
  store access fault at the original virtual address, unchanged memory,
  empty MMIO and an exact clocked endpoint preserving reachability, cache
  coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadObservedCoreFocused`
  recovers an ordinary load's matched fetch from the actual Sail observation.
  With a successful source decode and a walk crossing the lower SIG boundary,
  both machines trap at the original virtual address. The replay has empty
  MMIO, unchanged memory and an exact clocked endpoint preserving
  reachability, cache coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadObservedCoreFocused`
  recovers an ordinary load's matched fetch from the actual Sail observation.
  With a successful source decode and an aligned translation to `0x0C000020`,
  it gives the access fault on both
  machines at the original virtual address, with unchanged memory, empty
  MMIO, and an exact clocked endpoint preserving reachability, cache
  coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreObservedCoreFocused`
  recovers an ordinary store's matched fetch from the actual Sail observation.
  The source store decode determines the raw encoding and 12-bit immediate.
  For a walk crossing the lower SIG boundary it pairs the store access fault
  at the original virtual address. The replay has unchanged RAM, empty MMIO,
  and a clocked exact endpoint preserving reachability, cache coherence and
  machine PMM.
- `ScalarAccessExactBoardResetIllegalSourceFetch` starts with a noncompressed
  first RAM word that fails source decode. It builds the source illegal step
  and the actual sampled Sail fetch from the reset state. The concrete
  `0x6b` corollary discharges both encoding checks by computation.
- `ScalarAccessExactBoardResetReservedBasePairedFocused` pairs the actual
  cold-reset Sail trap for RAM word `0x6b` with the RocqVM illegal-instruction
  step. Both report the instruction word as the trap value. The Sail round
  preserves memory, has a slot 16 safe trace and retains the final slot 16
  guard. Any other observed Sail round has the same outcome.
- `ScalarAccessExactBoardResetCustomCsrSourceFetch` uses the reset RAM
  word `0x7ff02073` to obtain the source fetch, the actual sampled Sail
  fetch and the source illegal-instruction step. It derives the quiet
  interrupt sample directly from the exact board reset.
- `ScalarAccessExactBoardResetIllegalPairedFocused` pairs reset illegal
  instruction traps for any first RAM word with low bits `11`, failed
  source decode and Sail decode to `ILLEGAL`. The two sides report the same
  word as the trap value. The actual Sail macro preserves memory, has a
  slot 16 safe trace and retains the slot 16 guard. Its observed outcome
  is unique across Sail macro runs.
- `ScalarAccessExactBoardResetCustomCsrPairedFocused` pairs the actual
  cold-reset traps for CSRRS x0,x0 at address `0x7ff` from the first RAM word
  alone. The result gives the common trap value `0x7ff02073`, unchanged Sail
  memory, safe Sail events and the final slot 16 guard. Determinism fixes
  the observed outcome on other Sail runs. The active phase and full round
  are checked in `ScalarAccessExactBoardResetCustomCsrActiveSlot16` and
  `ScalarAccessBoardExactPmaResetUndefinedCustomCsrFocused`.
- `ScalarAccessExactBoardResetIllegalSourceEndpoint` computes the reset
  trap PC and machine CSRs for an arbitrary illegal-instruction trap value
  and fetched instruction-cache state. `ScalarAccessOrdinaryIllegalHandlerEndpointFields`
  projects the corresponding Sail fields and machine privilege from an actual
  machine-mode handler run followed by the canonical clock postlude.
- `ScalarAccessExactBoardResetIllegalEndpointFocused` derives the actual
  Sail trap PC and machine CSRs for a first aligned word decoded as ILLEGAL.
  `ScalarAccessExactBoardResetIllegalPairedEndpointFocused` proves those
  fields agree with the source trap when source decode fails, while carrying
  the unchanged Sail memory, slot 16-safe trace and final guard.
- `ScalarAccessBoardExactPmaResetUndefinedCustomCsrEndpointFocused` gives
  the actual cold-reset custom CSR macro with unchanged memory, slot 16
  safety, and the Sail trap PC, mepc, mcause and mtval. The handler
  projection uses the same run as the observable trap.
- `ScalarAccessExactBoardResetCustomCsrPairedEndpointFocused` pairs the actual source and Sail trap endpoints for
  the reset custom CSR word. Both sides have PC zero, the reset PC in
  mepc, illegal-instruction cause 2 and the raw word in mtval.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedLoadObservedCoreDecodeFocused`
  recovers the generated compressed decoder run from the source decode
  and the fetched misa.C bit. The replay uses the TLB from the observed
  fetch and proves the common access fault, empty MMIO projection,
  clocked endpoint and next exact board boundary.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadObservedCoreDecodeFocused` covers crossing loads at the lower SIG boundary.
  `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedStoreObservedCoreDecodeFocused` covers aligned stores at the upper boundary. Both derive
  the Sail decoder and redirect from source decode and preserve the TLB
  selected by fetch before replaying the data walk.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreObservedCoreDecodeFocused`
  covers stores crossing the lower SIG boundary. It derives Sail decode
  and execute from the source compressed decode, then replays the fault
  with the post-fetch TLB and proves the next exact board boundary.
- `ScalarAccessExactBoardResetSyncSourceFetch` proves the source
  `hart_step_using` trap and the aligned Sail fetch for the cold-reset
  ECALL and EBREAK words.
- `ScalarAccessExactBoardResetSyncMatchedFetch` derives matched source and
  Sail base fetches for both reset words, carrying the filled source
  instruction cache, the RAM fetch transactions, and the Sail register frame.
- `ScalarAccessSyncInstructionSlot16Trace` certifies the generated
  decode and execute phases for both instructions. Decode emits no events,
  and execute produces the Machine trap with a slot 16-safe trace.
- `ScalarAccessResetSyncHandlerSlot16` proves the actual Machine exception
  delegation and selected handler runs for both synchronous instructions.
  Both runs have slot 16-safe traces.
- `ScalarAccessResetSyncEndpointFields` identifies PC, mepc, mcause and mtval
  on the source trap and the clocked Sail handler endpoint for both reset
  instructions.
- `ScalarAccessBoardExactPmaObservedFenceIRawMatchedSourceDecode` combines
  a successful source decode with matched fetch runs to derive an actual
  retiring macro, the clocked exact board boundary, and slot 16 safety.
- `ScalarAccessBoardFenceISourceDecodedReplay` starts with
  `decode32 raw = Some I_FenceI` and constructs the generated Sail
  decoder result and retiring barrier run on the same word.
- `ScalarAccessRvcOrdinaryLoadDecodedReplay` starts with a successful
  source compressed-load decode and enabled misa.C. It produces the
  generated decoder run and its execution redirect with the same width,
  registers and effective-address immediate.
- `ScalarAccessRvcOrdinaryStoreDecodedReplay` starts with a successful
  source compressed-store decode and enabled misa.C. It produces the
  generated decoder run and its execution redirect with the same width,
  base register, data register and effective-address immediate.
- `ScalarAccessRawLoadStoreDecodeInversion` recovers the canonical encoding
  and sign-extended immediate from a successful ordinary load or store
  decode. For a supplied sign-extended 12-bit immediate it identifies the
  same immediate in the canonical word. A decoded LD forces the signed flag.

The cold-reset compressed-zero chain was rebuilt through
`ScalarAccessExactBoardResetCompressedZeroPaired` after the shared Bare and
aligned-fetch trace changes. The current roster has 3,231 unique proof
sources with no absent source or dependency outside the roster. After the
original dependency-compatible retirement objects were recovered, a serial
targeted replay check reused 1,950 timestamp-stale objects and reached
`ScalarAccessBoardExactPmaObservedFenceIRaw`. That legacy matcher module ran
out of memory under the 3,500,000 KiB limit. The focused FromDecode replay
checks separately.

`ScalarAccessResetSyncBoardFrame.v` checks the cold-reset synchronous trap
postlude's one-tick device relation and its board controls, TLB, reservation
address, hart ID, and updated MIP frame.

`ScalarAccessResetSyncExactRHart.v` checks the concrete post-trap
`R_hart` relation for both cold-reset synchronous instructions from
the matched pre-execution hart and the enabled clock increment.

`ScalarAccessExactBoardResetSyncCacheBoundary.v` checks the exact
board boundary after installing the cold-reset source fetch's
instruction cache fill. The source hart's TLB and CSR state and the
paired Sail register state still satisfy the boundary relation.

`ScalarAccessExactBoardResetSyncRound.v` checks the actual cold-reset
Machine ECALL and EBREAK rounds. The proof pairs the source trap with
the typed Sail outcome, unchanged Sail physical memory, the shared
sampled PC, and preservation of the PMP slot 16 guard by the safe trace.

`ScalarAccessExactBoardResetSyncBoundaryAfterCache.v` rebuilds the exact
board boundary after either trap and one clock tick, for any source
instruction-cache fill. It composes the device and register frames with
the concrete post-trap hart relation.

`ScalarAccessExactBoardResetSyncPairedEndpointFocused.v` combines the
actual source and Sail reset rounds with the shared sampled PC and
the architectural endpoint fields. For both ECALL and EBREAK, both
models reach PC zero and agree on mepc, mcause and mtval.

`ScalarAccessExactBoardResetSyncBoundary.v` links the source hart step
and actual typed Sail macro to the exact next board boundary for
Machine ECALL and EBREAK at cold reset. The Sail macro preserves
physical memory and the PMP slot 16 guard.

`ScalarAccessLuiGeneratedSlot16Run.v` runs the generated LUI decoder
and execution for any 20-bit immediate and register index. Its actual
register-write trace is safe for PMP slot 16, including writes to x0.

`ScalarAccessExactBoardResetLuiSourceStep.v` proves the source fetch and
retiring hart step for an encoded cold-reset LUI with arbitrary immediate and
destination register. It also supplies the matching generated Sail base fetch.

`ScalarAccessExactBoardResetLuiRetireRHart.v` relates the source integer
write and retirement to the clocked Sail success endpoint. Its premises
capture the entry-state hart relation, the sampled register frame and
the two counter gates, and it covers every destination register.

`ScalarAccessExactBoardResetLuiMacroFocused.v` executes the generated
Sail cold-reset LUI macro with one tick and unchanged physical memory.
It proves the typed retirement observation and identifies the endpoint
as the postlude of the exact destination-register write.

`ScalarAccessExactBoardResetSyncSourceLabelledRound.v` gives the labelled
cold-reset source macro for Machine ECALL and EBREAK, with the reflected
silent source schedule through one CLINT tick, its relaxed-board embedding
and empty MMIO. The schedule construction also applies to a labelled
source step with unchanged RAM and empty store buffers.

`ScalarAccessExactBoardResetLuiRHart.v` instantiates the retirement
postlude at the exact reset state. For every fetched instruction cache,
destination and value, it relates the source register write, counter
updates and PC advance to the clocked Sail retirement.

`ScalarAccessExactBoardResetSyncSynchronized.v` combines these results.
For Machine ECALL and EBREAK, the labelled source macro and actual Sail
macro reach an exact board boundary after one tick, agree on the trap
observation, preserve RAM, and leave the MMIO projection empty. The
Sail trace preserves the PMP slot-16 guard.

`ScalarAccessExactBoardResetLuiBoundaryFocused.v` combines the observed
Sail LUI retirement with the exact source endpoint. A reflected silent
source schedule suffices to obtain the exact next board boundary.

`ScalarAccessExactBoardResetAuipcSourceStep.v` proves the source fetch and
retiring step for a cold-reset AUIPC with arbitrary immediate and destination.
The destination write adds the sign-extended upper immediate to the sampled
source PC. The theorem supplies the matching generated Sail base fetch.

`ScalarAccessExactBoardResetLuiSourceLabelledRelaxed.v` proves the labelled
source LUI round with one CLINT tick, silent and relaxed reachability, empty
MMIO and byte coherence between the updated instruction cache and RAM.

`ScalarAccessExactBoardResetAuipcMacroFocused.v` proves the actual generated
Sail AUIPC macro for arbitrary immediate and destination, including typed
retirement, exactly one clock tick and unchanged physical memory.

`ScalarAccessExactBoardResetUpperImmSourceLabelled.v` factors the source
schedule for upper-immediate retirement. Given a successful source fetch
and retiring step, it supplies the labelled schedule and coherent cache.

`ScalarAccessExactBoardResetUpperImmBoundary.v` reconstructs the exact
board boundary from the clocked generated retirement, the silent source
step, and the shared destination value. It preserves the board controls.

`ScalarAccessExactBoardResetLuiSynchronized.v` pairs those LUI executions
from cold reset. The labelled source macro and generated Sail macro both
retire, leave the MMIO projection empty and reach a clocked exact-board
boundary with a coherent instruction cache. The theorem supplies both
silent and relaxed source reachability.

`ScalarAccessExactBoardResetAuipcSynchronized.v` pairs cold-reset AUIPC
for every immediate and destination. The source and Sail use the same
sampled PC for the destination write, retire with empty MMIO and reach
a clocked exact-board boundary with a coherent instruction cache.

### Exact reset instruction schedules

- `ScalarAccessExactBoardResetSyncCanonicalInvariant` establishes the canonical cache invariant at the computed Machine ECALL and EBREAK endpoints.
- `ScalarAccessExactBoardResetLuiSchedulePrefix` prepends the exact reset LUI round to any suffix admitted by the RAM outcome schedule matcher, preserving typed observations and the final exact invariant.
- `ScalarAccessExactBoardResetCompressedFetch` matches the source and Sail fetch paths for an arbitrary compressed reset halfword and proves Sail fetch slot-16 safety.
- `ScalarAccessExactBoardResetCAddiSourceStep` derives a two-byte source fetch and integer ALU step from the reset halfword and its C.ADDI fields.
- `ScalarAccessExactBoardResetCAddiPhysicalBody` checks Sail’s generated C.ADDI decoder and execution of its lowered ADDI body under the physical handler.
- `ScalarAccessExactBoardResetRegisterSourceLabelled` constructs the source labelled and silent round for a register write given its fetch and RAM bus witnesses, including the relaxed trace and empty MMIO projection.
- `ScalarAccessExactBoardResetRegisterRetireRHart` relates the source and Sail register-write retirement states with the supplied instruction length and matching writeback value.
- `ScalarAccessExactBoardResetCAddiMacro` constructs the actual generated Sail macro from the reset compressed fetch, interrupt and trigger phases, and redirected ADDI body. It proves retirement after one clock tick with unchanged physical memory.
- `ScalarAccessExactBoardResetRegisterBoundary` uses the reflected source schedule to derive the exact clocked board endpoint and preserved controls for register retirement at the supplied instruction length.
- `ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace` replays each exact RAM schedule round with its typed outcome and bus trace in the relaxed model, including its MMIO projection and relaxed board reachability.
- `ScalarAccessExactBoardResetRegisterSynchronized` pairs the labelled reset register-write step with observed Sail retirement and derives the next exact invariant, including source cache coherence and relaxed replay.
- `ScalarAccessExactBoardResetCAddiPaired` pairs reset C.ADDI for all certified fields with nonzero destination, including typed Sail retirement, the clocked boundary, and empty MMIO.
- `ScalarAccessExactBoardResetSyncStrengthened` pairs Machine ECALL and EBREAK with the exact cache-filled source endpoint, typed Sail trap, one clock tick, empty MMIO, and slot-16 safety.
- `ScalarAccessBoardExactPmaRamOutcomePrefix` composes a typed reset round with unchanged RAM and an admitted Sail suffix. Determinism identifies the prefix memory with the clocked source endpoint.
- `ScalarAccessExactBoardResetAuipcSchedulePrefix` instantiates that composition with the generated cold-reset AUIPC and its matching source round.
- `ScalarAccessExactBoardBareColdAlignedRvc` constructs a two-byte RAM bus fetch on a related Bare boundary with word alignment and a compressed halfword. The source fills a coherent instruction cache, and the Sail fetch returns the same halfword with unchanged registers and memory and a slot-16-safe trace.
- `ScalarAccessExactBoardResetRegisterSuccessorFetch` establishes the source fetch conditions after a four-byte reset register write, including the exact successor PC, PMP and RAM range, and absence of a pending interrupt for arbitrary interrupt inputs.
- `ScalarAccessExactBoardResetCAddiSchedulePrefix` and `ScalarAccessExactBoardResetSyncSchedulePrefix` extend the typed RAM schedule by a paired reset C.ADDI or Machine ECALL/EBREAK round before an admitted suffix.
- `ScalarAccessExactBoardBareColdRvcResidueTwo` constructs the paired halfword fetch and coherent source cache fill when the Bare PC is two modulo four. Its Sail result frames registers and physical memory.
- `ScalarAccessExactBoardBareColdAlignedRvcMatchedRound` composes either halfword fetch position with a compressed register-write body on a related Machine boundary. It constructs a typed retiring RAM outcome round, preserves physical RAM, and reestablishes the exact boundary, the board controls, and source cache coherence. The original word-aligned lemma remains available.
- `ScalarAccessBoardExactPmaRamRelaxedReplay` starts with an admitted generated Sail schedule from exact reset and derives its typed relaxed source trace, MMIO projections, and final exact invariant.
- `ScalarAccessExactBoardResetLuiCAddiSchedule` constructs consecutive LUI and C.ADDI retirements from the words at reset PC and reset PC plus four. The second round starts from the actual LUI endpoint. Both rounds preserve physical memory and the final board boundary satisfies the exact invariant.
- `ScalarAccessBoardExactPmaRamOutcomeScheduleAppend` appends any two typed RAM outcome schedules at their shared source boundary and final Sail register state, preserving the input, boundary, and observation lists.
- `ScalarAccessExactBoardResetLuiCAddiSourceFacts` establishes the next source PC at `0x80000006`, with Bare Machine translation, W2 RAM and PMP permissions, and no pending interrupt.
- `ScalarAccessExactBoardResetLuiTwoCAddiSchedule` constructs three consecutive retirements from the reset LUI and the C.ADDI halfwords at `0x80000004` and `0x80000006`. Each round starts from the actual source and Sail endpoints of the preceding round, and the final exact invariant and physical memory are preserved.
- `ScalarAccessExactBoardBareRvcRamSchedule` turns any finite source path with certified compressed ALU fetches into a typed RAM schedule, with consecutive step numbers, an exact final boundary, and unchanged physical memory.
- `ScalarAccessExactBoardBareRvcRamProgram` constructs the source path from a RAM encoding certificate for a list of compressed ALU instructions. The proof carries the actual writeback and cache fill to each successor and preserves the fetch guards through the PC, privilege, PMP and interrupt state.
- `ScalarAccessExactBoardResetLuiRvcProgram` constructs the reset LUI round and a certified compressed ALU program of arbitrary length as one typed schedule. The compressed suffix starts with the actual updated hart and Sail state after LUI. The number of suffix observations equals the program length, and the final board invariant and physical memory are preserved.
- `ScalarAccessExactBoardResetRvcFetchDomain` derives the width-specific fetch range from the reset RAM window and PC residue, including a halfword at the end of RAM. Reset Machine PMP permits either fetch width.
- `ScalarAccessBoardExactPmaRamOutcomeSailSchedule` extracts the generated Sail schedule from a typed RAM schedule. Sail determinism identifies the boundaries, final state and physical memory of every generated run with the same inputs.
- `ScalarAccessExactBoardResetRvcProgram` executes a certified compressed ALU program directly from cold reset and preserves the exact boundary and physical memory.
- `ScalarAccessBoardExactPmaRamOutcomeSailRelaxed` derives a typed relaxed source trace with the same observations and per-round MMIO projections for any generated Sail schedule whose inputs have a typed RAM certificate.
- `ScalarAccessExactBoardResetRvcProgramFromLength` derives all per-instruction fetch premises from the RAM encodings, the starting PC residue and one global byte bound. `ScalarAccessExactBoardResetRvcProgramFromLengthConvenience` uses that certificate to construct the schedule directly from cold reset.
- `ScalarAccessExactBoardResetAuipcEndpointFocused` exposes the exact cache-filled source hart and clocked board state after the paired reset AUIPC, including the addition to the pre-retirement PC.
- `ScalarAccessExactBoardResetAuipcRvcProgram` composes the actual reset AUIPC endpoint with an arbitrary certified compressed ALU suffix. It carries the updated source PC and register state into the suffix and preserves the exact final boundary and physical memory.
- `ScalarAccessExactBoardResetUpperRvcProgramFromLength` derives the compressed suffix fetch premises after reset LUI or AUIPC using the encoded bytes and one global RAM bound.
- `ScalarAccessBoardExactPmaRamOutcomeSailSafety` transfers any predicate of final RAM and the ordered typed outcomes with per-round MMIO from the relaxed model to generated Sail runs with a typed RAM schedule certificate.
- `ScalarAccessExactBoardMixedIntegerRamSchedule` constructs typed schedules for arbitrary certified sequences of compressed ALU and word-aligned LUI/AUIPC instructions. It carries the actual source and Sail endpoints into each round and preserves final physical memory and the exact boundary. The induction takes an explicit aligned upper-instruction round provider.
- `ScalarAccessExactBoardBareUpperAlignedRound` constructs the source and generated Sail LUI/AUIPC retirement from an arbitrary exact Bare Machine boundary with word-aligned, permitted RAM fetch. The proof carries both fetched halfwords into the coherent source cache, preserves physical memory and controls, and establishes the next clocked exact boundary.
- `ScalarAccessSourceAlignedUpperRetireFields` establishes the source PC advance and preserved wait, privilege, PMP and interrupt enable fields through LUI/AUIPC writeback and retirement.
- `ScalarAccessExactBoardMixedUpperRoundAdapter` discharges the mixed schedule’s aligned LUI/AUIPC round provider using the actual paired round and the source retirement frame.
- `ScalarAccessExactBoardMixedIntegerRamCertificateFromGlobalBound` derives the mixed schedule’s fetch and PMP premises from the instruction encodings at the reset PC and a single RAM byte bound. It tracks the two compressed-instruction residues and requires word alignment for LUI/AUIPC.
- `ScalarAccessExactBoardResetMixedIntegerRamSchedule` constructs the mixed compressed ALU and word-aligned LUI/AUIPC schedule from cold reset and the global byte bound. `ScalarAccessExactBoardResetMixedIntegerRamScheduleClosed` supplies the verified upper-instruction provider internally.
- `ScalarAccessExactBoardBareAlignedFetchCallback` pairs the handwritten and generated four-byte RAM fetches from coherent machine-mode Bare state. It supplies the fetched cache and register frame independently of the instruction family.
- `MacroScheduleForwardFromDeterminacy.source_macro_forward_from_backward_and_endpoint_agreement` derives a forward match from backward coverage when source outcomes agree and Sail boundary relatedness transports across the source endpoint relation.
- `ScalarAccessExactBoardBareBaseAluForwardRound` uses the common matched-fetch interface to construct a paired BaseALU retirement from an exact Bare Machine boundary. It preserves cache coherence, advances the PC by four, and frames PMP and the interrupt and wait conditions for the next round.
- `ScalarAccessExactBoardResetMixedIntegerSailRelaxed` derives a generated Sail run from the cold-reset mixed integer certificate. Every generated run with those inputs has the same boundaries, final state and physical memory, and admits the corresponding typed relaxed source trace with the same per-round MMIO.
- `ScalarAccessExactBoardLinearRamSchedule` constructs a typed schedule from a per-instruction provider and a linear RAM certificate. Each provider advances the source PC by the instruction width and preserves physical memory, PMP and readiness. The induction carries the exact source and Sail endpoints and preserves the instruction count.
- `ScalarAccessExactBoardBareBaseAluLinearRound` supplies the generic linear schedule with a checked BaseALU provider for aligned RAM instructions. It derives the matched fetch from the encoding and packages the actual source and generated Sail rounds.
- `ScalarAccessExactBoardBareFenceIForwardRound` constructs the paired FENCE.I round from a matched fetch. It flushes the source instruction cache, preserves physical memory, emits no MMIO, and restores the clocked exact boundary and the readiness conditions.
- `ScalarAccessExactBoardMixedLinearProviders` adapts the compressed ALU and aligned LUI/AUIPC providers to the generic linear RAM schedule and preserves the exact board boundary and physical memory.
- `ScalarAccessSourceRetiredStepFetchPrefix` extracts the read-only instruction-fetch prefix from any handwritten retiring step with a bus event, including steps that append data transactions.
- `ScalarAccessSourceLabeledMacroFetchInversion` recovers the RAM-preserving fetch route of a retiring handwritten macro. Its fetch length, raw bits, instruction and TLB agree with an independently served canonical fetch when both use the same RAM and coherent initial cache. Both theorems are closed under the global context.
- `ScalarAccessExactBoardBareResidueTwoFetchCallback` pairs four-byte machine-mode Bare fetches starting at an address congruent to two modulo four. It uses two permitted halfword reads and carries the coherent source cache and the generated Sail register and translation-cache frames.
- `ScalarAccessExactBoardResetIntegerFenceAluLinear` combines the checked compressed and upper-immediate providers with aligned BaseALU and a FENCE.I provider into one typed linear schedule. The FENCE.I provider supplies the actual paired round, the clocked boundary and the PC and memory frames.
- `ScalarAccessExactBoardBareBaseAluResidueTwoLinearRound` supplies the BaseALU linear provider when the PC is two modulo four. Its actual Sail fetch uses the related state's MISA C bit and two permitted halfword reads. The paired retirement advances by four and preserves the exact boundary, physical memory, PMP and readiness.
- `ScalarAccessExactBoardReset32BitFetchDomain` derives RAM range and reset PMP checks for a word fetch and both of its halfword fetches from one four-byte address bound. It also proves that the four-byte PC advance preserves the residue when it does not wrap.
- `ScalarAccessSourceLabeledMacroRetiredComponents` extracts the actual retiring instruction step, its bus route, and the final store-buffer drain route from a handwritten macro. The observed bus trace is the instruction event followed by exactly those drain transactions.
- `ScalarAccessExactBoardResetIntegerFenceAluCertificateFromGlobalBound` builds the aligned four-family schedule certificate from the instruction bytes and one global RAM bound. The FENCE.I head is supplied by the round provider.
- `ScalarAccessExactBoardResetIntegerFenceAluResidueLinear` dispatches the same four families with BaseALU and FENCE.I allowed at either halfword position. It consumes the two checked BaseALU providers and one FENCE.I provider that accepts both positions.
- `ScalarAccessExactBoardResetIntegerFenceAluResidueDomainCertificate` derives the word or two-halfword fetch premises for each certified instruction from one global RAM byte bound. It tracks alignment through compressed and four-byte instructions.
- `ScalarAccessExactBoardResetIntegerFenceAluResidueColdWrapper` constructs a generated Sail run for the four-family cold-reset certificate given the FENCE.I round provider. Every Sail run with those inputs has the same boundaries and endpoint and admits the matching typed relaxed trace with the same per-round MMIO.
- `ScalarAccessExactBoardControlFlowRamSchedule` builds an exact typed schedule from a certificate indexed by the predicted successor hart. Fetch range and decode premises for a later step can depend on the target selected by earlier register and PC updates.
- `ScalarAccessExactBoardBareFenceIResidueProvider` supplies the exact FENCE.I round at either halfword position. It selects a matched fetch and reuses the common retirement proof.
- `ScalarAccessSourceBaseAluStepClassifier` recovers the actual RAM-backed instruction fetch and exact BaseALU retirement from a handwritten retiring step under a coherent canonical fetch. The instruction event consists of the actual fetch transactions.
- `ScalarAccessSourceBaseAluMacroClassifiedCertificate` identifies the actual instruction fetch and BaseALU retirement inside a retiring direct RAM macro. The empty store buffer yields no drain, all transactions are successful RAM reads, and final RAM is unchanged.
- `ScalarAccessSourceBaseAluMacroEndpointDeterminism` relates any two such retiring macros with the same coherent canonical BaseALU fetch. Their complete final hart states (including the selected translation cache and instruction cache) and final RAM agree.
- `ScalarAccessSourceBaseAluBusStepClassifier` classifies arbitrary bus-boundary steps from an empty store buffer under a coherent canonical BaseALU fetch. The selected instruction retires and its bus event consists of the actual fetch transactions.
- `ScalarAccessSourceBaseAluMacroOutcome` proves that every direct RAM macro for the coherent canonical BaseALU fetch retires when the hart is ready and no interrupt is pending.
- `ScalarAccessExactBoardBareBranchMatchedRound` pairs actual aligned Bare-mode branch fetch and retirement. It computes the successor PC from the condition and source registers, and preserves RAM and the clocked exact boundary.
- `ScalarAccessBoardExactPmaRamOutcomeBoundarySafety` transfers an inductive relaxed-source safety invariant to every boundary of a certified generated Sail RAM schedule, with the corresponding outcome and MMIO projection for each round.
- `ScalarAccessExactBoardBareBranchControlFlowSchedule` iterates the checked aligned branch round. Its certificate checks each instruction at the actual successor hart's PC, so taken targets and fallthrough addresses govern the next fetch.
- `ScalarAccessBoardRamRouteLoadInversion` recovers the underlying direct RAM transition from an exact-board routed load known to lie inside RAM, with the same response and resulting RAM.
- `ScalarAccessExactBoardBareBranchForwardRound` proves paired branch retirement from the common fetch callback, so branch execution and the resulting exact boundary can be reused with either fetch geometry.
- `ScalarAccessExactBoardBaseAluReplaceSourceRound` matches an independently supplied direct RAM macro for the same coherent BaseALU fetch with the canonical Sail retirement. The actual source macro retires with the same complete hart and RAM endpoint, preserves the exact boundary, and has the same empty MMIO projection.
- `ScalarAccessBoardRamRouteLoadResponseFrame` proves that an actual in-range exact-board load returns the canonical RAM value and leaves the entire system state unchanged. Its premises allow an arbitrary response from the router.
- `ScalarAccessExactBoardResetIntegerBranchComputePureLean` converts RAM encodings and a local byte bound at each actual successor into a mixed RVC, upper-immediate, BaseALU, and branch control-flow certificate. Later branch conditions use the predicted full register state after earlier writebacks.
- `ScalarAccessBoardRamRouteLoadPrefixInversion` recovers the direct RAM trace and full board frame for a routed prefix of in-RAM loads. The response and frame come from the actual route.
- `ScalarAccessSourceBaseAluRoutedBusStepClassifier` recovers the actual retirement of an arbitrary BaseALU bus-boundary step given reflection of its routed fetch prefix. `ScalarAccessExactBoardBaseAluRoutedSourceMacro` lifts that classification to a direct RAM macro for the actual board-hart step and routed state.
- `ScalarAccessExactBoardBareBranchResidueTwoRound` and `ScalarAccessExactBoardBareUpperResidueTwoRound` check the two-halfword fetch and paired retirement for branch and upper-immediate instructions at PC congruent to two modulo four. The compute certificate admits both fetch geometries for these families.
- `ScalarAccessExactBoardResetBranchComputeRoundInterface` specifies the full next-hart state for each mixed compute family. `ScalarAccessExactBoardResetBranchComputeSchedule` constructs the typed schedule given those family rounds, and checks each instruction's fetch at its computed successor.
- `ScalarAccessBoardExactPmaGeneratedTypedMatcher` derives a matcher for an arbitrary generated Sail run from a typed canonical witness. Sail macro determinism identifies the actual run's observation, endpoint and memory with the witness.
- `ScalarAccessExactBoardResetRvcConcreteRoundAdapter`, `ScalarAccessExactBoardResetBranchComputeBaseAluAdapter`, and `ScalarAccessExactBoardResetBranchComputeBranchAdapter` discharge the corresponding round premises of the mixed compute certificate. The BaseALU and branch adapters handle both word-aligned and split halfword fetch positions.
- `ScalarAccessExactBoardResetUpperConcreteRoundAdapter` installs the actual LUI/AUIPC pair for both fetch geometries, completing the four independently checked compute adapters.
- `ScalarAccessExactBoardResetBranchComputeClosed` and `ScalarAccessExactBoardResetBranchComputeRelaxed` instantiate the cold exact reset boundary and lift a mixed compute encoding certificate to a generated Sail schedule and matching relaxed trace. Both take the family-round dispatcher as a premise. The typed schedule preserves RAM and ROM and recovers the exact final boundary.
- `ScalarAccessExactBoardBareFetchRouteReflection` inverts an actual Machine-mode bare fetch served by the board. When every PMA-approved fetch halfword lies in RAM, the same request/response list has a direct RAM execution and leaves the entire system unchanged. The proof covers traps, cache hits, and both instruction lengths. `ScalarAccessSourceRoutedBusClock` uses that full board frame to identify the endpoint of the actual bus step followed by the CLINT tick.
- `ScalarAccessExactBoardResetBranchComputeRoundDispatcher` combines the four family contracts by case analysis and keeps concrete adapter imports out of the replay induction.
- `ScalarAccessExactBoardBaseAluReplaceRoutedRound` consumes an actual routed BaseALU retirement and its transaction execution. It produces the typed Sail round for that source observation, with the canonical final boundary, unchanged RAM and an empty MMIO projection.
- `ScalarAccessExactBoardResetBranchComputeConcreteRelaxed` installs all four actual round adapters. For any cold-reset mixed compute encoding certificate, it constructs a generated Sail schedule and identifies every Sail schedule on those inputs with a matching relaxed source trace. The theorem includes both fetch geometries and branch successors computed from earlier register writes. The combined module compiled under the existing memory and time bounds using `OCAMLRUNPARAM=o=4,O=15` and separate imports.
- `ScalarAccessExactBoardBaseAluRoutedCanonicalRound` identifies the full hart endpoint of an actual routed BaseALU retirement and its CLINT tick with the canonical round. `ScalarAccessExactBoardBaseAluRoutedApertureRound` discharges the route-reflection premise from the exact board's RAM aperture.
- `ScalarAccessExactBoardResetBranchComputeAppendTypedSuffix` appends any typed suffix supplied at the exact final compute boundary. The combined schedule generates an actual Sail schedule and identifies any same-input generated schedule with a relaxed source trace.
- `ScalarAccessBoardRamRouteAccessInversion` recovers direct RAM traces from actual in-aperture board traces for loads, stores and AMOs. `ScalarAccessExactBoardRamRouteTraceFrame` preserves non-RAM devices and absence of nonzero harts. After the executing hart is overwritten, the whole hart map matches the direct commit.
- `ScalarAccessSourceRoutedRamBusMacro` derives a direct labeled instruction outcome from the actual source instruction and the reflected direct bus and drain traces. `ScalarAccessSourceReadyInternalStep` classifies internal steps under ready/no-IRQ as TLB or instruction-cache eviction.
- `ScalarAccessExactBoardRoutedRamBusMacroSchedule` constructs the labeled direct macro and the silent board execution from an actual in-RAM routed body and reflected drain trace. It reuses the actual body bus execution, including AMOs, commits the active hart, drains store entries one at a time, then performs the CLINT tick.
- `ScalarAccessExactBoardRoutedRamBusCommit` needs only the aperture condition for each buffered byte after the actual bus step. It constructs the actual drain schedule and CLINT tick, with final RAM given by the ordered `commit_buffer` fold.
- `ScalarAccessExactBoardWfiIdleTypedRound` packages the actual waiting-hart idle step and CLINT tick with the exact successor boundary and the `HWfiIdle` observation. The Sail run works with any supplied clock policy that ticks once for each result.
- `ScalarAccessExactBoardWfiIdleTypedMatcher` derives the handwritten no-pending-interrupt premise from the actual generated wake probe. Determinism identifies the resulting typed idle step with the independently supplied Sail macro, including its endpoint and observation.
- The mixed compute replay and suffix append expose the complete final hart as the fold of the certified instruction updates, so the next round can use its registers and PC.
- `ScalarAccessExactBoardResetBranchComputeFoldStatus` carries unchanged privilege, wait state, `mie` and PMP through the exact final-hart fold. Any typed suffix starting from the cold compute endpoint can use the resulting ready predicate.
- `ScalarAccessSourceLoadRoutedBusStepClassifier` recovers the fetch and data subtraces of an actual routed 32-bit LOAD retirement. `ScalarAccessSourceLoadRoutedBusCanonicalOutcome` uses direct RAM reflection to identify the canonical data transactions, value and data TLB. Its full endpoint retains the actual fetched I-cache.
- `ScalarAccessSourceStoreRoutedBusStepClassifier` inverts an actual routed 32-bit STORE retirement. `ScalarAccessSourceStoreRoutedBusCanonicalOutcome` establishes equality of the data transaction list, resulting store buffer, translation cache and reflected body RAM, retaining the actual I-cache. The STORE and LOAD inversions share the coherent-fetch classification tactic.
- `ScalarAccessExactBoardSourceLoadRoutedBusCanonicalOutcome` specializes routed LOAD classification to the exact board. An in-RAM request condition on the complete event suffices to reflect the data suffix, identify its transactions and value, and prove that the bus execution leaves the full system unchanged.
- `ScalarAccessExactBoardStoreRoutedApertureRound` specializes routed STORE classification to the exact board. The actual data suffix has the canonical transactions and produces the canonical body RAM. The complete retired hart retains the fetched I-cache and has the canonical store buffer and data TLB.
- `ScalarAccessExactBoardEbreakMatchedCore` proves a matching exact-board source macro and actual generated Sail macro for a matched 32-bit EBREAK fetch. `ScalarAccessExactBoardResetEbreakMatchedFetchProvider` constructs the required match at a reachable Machine-mode bare boundary with the reset PMP profile and EBREAK encoding in RAM, covering word-aligned and split fetches.
- The routed LOAD and STORE classifiers also reflect the actual fetch prefix to direct RAM. `ScalarAccessSourceRoutedBranchUpperClassifier` recovers the complete hart endpoint of an actual routed branch or upper-immediate instruction, including its fetched TLB and I-cache, and proves that its complete event is a read-only RAM fetch. The proof allows either instruction length.
- `ScalarAccessExactBoardEbreakTypedRound` packages the actual EBREAK macros with their clock schedule, controls and exact final boundary. `ScalarAccessExactBoardResetEbreakTypedSuffix` instantiates a singleton typed schedule at any ready reset-profile boundary with a guarded EBREAK encoding in RAM. The resulting trap has cause 3 at the current PC and retains the actual fetched cache state.
- `ScalarAccessSourceFetchICacheDeterminism` proves that successful coherent RAM fetches from the same boundary yield the same I-cache for both instruction lengths, including when one execution hits the cache and the other fills it.
- `ScalarAccessExactBoardRamOutcomeReplaceSource` replaces the handwritten transaction label of a typed round with an independently derived source macro at the same hart and RAM endpoint with the same architectural outcome.
- `ScalarAccessExactBoardWfiEntryTypedMatcher` constructs the clocked typed WFI entry round and matches an arbitrary generated Sail run to it using a source-admissibility callback. The result retains the generated endpoint and uses the caller's tick policy when that policy ticks on each outcome.
- `ScalarAccessExactBoardWfiEntryGeneratedMatcher` derives the readiness, privilege, paging and no-interrupt conditions for handwritten WFI from the actual generated Sail WFI route, then applies the typed matcher.
- `ScalarAccessExactBoardPendingInterruptControls` exposes preservation of the Sail board's control registers across a matched pending-interrupt macro, including its clock update.
- `ScalarAccessSourceRoutedEbreakClassifier` recovers the actual RAM fetch, I-cache and exact trap endpoint for routed EBREAK and ECALL source macro bodies. ECALL uses the current privilege to determine the trap cause.
- `ScalarAccessExactBoardResetComputeEbreakSuffix` appends an actual generated EBREAK to a certified mixed compute schedule from cold reset. The final trap uses the computed hart's PC, and any admitted Sail run on the combined inputs has the same boundaries and a matching relaxed handwritten trace. The prefix uses the generic family round interface.
- `ScalarAccessExactBoardPendingInterruptTypedRound` packages the actual selected interrupt and tick as a typed exact RAM round. It preserves cache coherence and controls, emits the selected interrupt cause, and uses any supplied policy that ticks once for each result.
- `ScalarAccessSourceEmptyBufferMacro` lifts an actual served bus step with empty entry and exit store buffers to a labeled macro, retaining the served transactions verbatim.
- `ScalarAccessExactBoardTaggedMutableRamReplay` composes any finite sequence of tagged Sail rounds using a typed matcher for each tag. It threads the memory produced by each round through the next.
- `ScalarAccessExactBoardBranchUpperRoundReplaceSource` replaces the canonical transaction label of a 16- or 32-bit branch or a 32-bit LUI or AUIPC with the actual board-routed source event. Coherent-fetch determinism aligns the full cache endpoint before the replacement.
- `ICacheCoherentSubset` keeps exactly the cached bytes agreeing with committed RAM and proves that every coherent subcache is contained in the result.
- `ICacheCommitBufferCoherence` proves that draining a store buffer preserves existing instruction cache coherence when each store byte misses the cache or writes the value already cached at its address.
- `ScalarAccessBoardExactPmaMixedGeneratedObservedSchedule` instantiates tagged replay with the checked generated typed matcher and an observed-RAM matcher parameter. Each head receives the preceding round's actual Sail memory, including writes.
- `ScalarAccessExactBoardSilentICacheEvictionBoundary` restores the full reset-reachable, coherent fetch invariant from a reachable architectural boundary in one actual silent I-cache eviction. It retains the maximal coherent subcache and uses the same Sail state and RAM.
- `ScalarAccessExactBoardSoftwareTrapRoutedRoundReplaceSource` transports typed EBREAK and ECALL rounds to the actual routed source bus labels, retaining the exact trap cause, trap value and full fetched cache endpoint.
- `ScalarAccessExactBoardPendingInterruptGeneratedMatcher` derives the handwritten pending IRQ and target privilege from the actual generated dispatch and matches any corresponding generated execution using its own tick policy. The vector, EPC and status guards remain explicit.
- `ScalarAccessBoardExactPmaCacheRepairableRound` retains the exact macro endpoint before cache repair and appends a genuine silent eviction in the relaxed board. The repaired boundary has coherent I-cache and the same ROM and RAM as the pre-repair endpoint.
- `ScalarAccessExactBoardTaggedMutableRamReplayRelaxed` turns any admitted tagged mutable-RAM Sail schedule into a relaxed source trace with the same typed boundary observations and per-round MMIO projections, and retains the exact final Sail memory.
- `ScalarAccessBoardExactPmaCacheRepairableSchedule` composes actual Sail macros with matched source macros and silent cache repair. Each round passes its updated memory and repaired boundary to the next, preserving the board controls and the relaxed source path.
- `ScalarAccessBoardExactPmaActualBaseFetchMatchLean` identifies an arbitrary supplied generated 32-bit fetch with its direct RAM source fetch, preserves the resulting I-cache coherence, and carries the matched translation cache and register frame.
- `ScalarAccessBoardExactPmaCacheRepairableRelaxedTrace` realizes each repaired schedule as a relaxed trace with the same input sequence, actual Sail boundaries and typed source observations. The trace exposes each MMIO projection and each silent repair, and transfers a safety property established at every reachable relaxed macro to all its matched Sail boundaries.
- `ScalarAccessExactBoardTaggedCacheRepairReplay` composes distinct repairable round matchers selected by a per-instruction tag. It retains the actual Sail memory, the exact final repaired boundary and a relaxed path to the endpoint.
- `ScalarAccessBoardExactPmaReachableStoreBeforeCacheRepair` reflects an actual generated STORE into a clocked handwritten macro with the exact committed RAM and architectural boundary. Its route condition allows writes to cached instruction bytes and leaves cache coherence to the subsequent repair.
- `ScalarAccessBoardExactPmaActualBaseFetchMatchFromSource` matches the generated fetch to an independently executed direct RAM source fetch. It preserves the actual source transaction list and proves agreement of the decoded instruction, TLB and I-cache even when cache hits change that list.
- `ScalarAccessExactBoardSpecialControlGeneratedUnion` exposes one typed matcher for actual generated pending interrupts, WFI entry and WFI idle, with case-specific admission and endpoint conditions.
- `ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable` connects an actual admitted generated STORE to the repairable matcher. It retains the supplied Sail endpoint and tick policy, commits the same RAM in the source macro, and supplies the silent eviction and full repaired boundary needed by the next round.
- `ScalarAccessExactBoardEbreakTypedRoutedConnector` connects a matched EBREAK fetch to an independently served source bus step. The typed round retains the actual served transactions and the complete source trap endpoint with cause 3 and the original PC as trap value.
- `ScalarAccessExactBoardRamOutcomeActualRun` transports a typed round to an independently supplied generated Sail execution. The tick policies only need to agree on the candidate's waiting result. The theorem identifies the actual waiting bit, register state, memory, and effect trace.
- The routed EBREAK and ECALL source replacement lemmas state explicitly that the returned observation uses the transactions of the supplied routed step and that the complete matched hart equals the endpoint of that step.
- `ScalarAccessExactBoardEbreakActualRoutedRound` matches an independently supplied generated Sail EBREAK to an independently served Machine-mode source bus event. It derives the trap guards from reset reachability, identifies the complete source endpoint and actual transaction sequence, and preserves the supplied Sail trace and final memory.
- `ScalarAccessExactBoardTaggedCacheRepairSafeTrace` combines tagged replay, per-round relaxed execution, and safety transfer. It retains the original inputs, typed observations, actual Sail boundaries and final memory.
- `ScalarAccessSourceStoreRetiredBodyExtract` inverts a direct RAM STORE macro into its actual fetch, data and drain transactions. It identifies the same buffered writes, data TLB and body RAM as an independently supplied canonical STORE.
- `ScalarAccessExactBoardResetTaggedCacheRepairSafeTrace` instantiates tagged safety replay at cold reset. Every admitted round retains its supplied Sail trace and corresponding source observation, and the final board is reachable by the relaxed source execution.
- `ScalarAccessExactBoardCacheRepairableReplaceSource` replaces the source macro in a repairable round with an independently executed macro at the same architectural outcome, complete hart endpoint and committed RAM.
- `ScalarAccessExactBoardWfiTwActualRunBridge` matches any supplied generated run under the certified Supervisor TW conditions to the exact routed source trap. It derives that waiting clears and memory stays fixed, and retains the actual trace, architectural endpoint and slot-16 safety.
- `ScalarAccessExactBoardEcallPostlude` verifies the generated ECALL handler and clock update for both Machine and Supervisor trap targets, including the privilege-dependent cause and zero trap value.
- `ScalarAccessSourceRoutedStoreSourceRelabel` matches the complete endpoint and committed RAM of an independently classified routed STORE to a direct STORE macro. The resulting label uses the actual routed transactions followed by the store-buffer drain.
- `ScalarAccessExactBoardEcallMatchedCore` connects the generated ECALL dispatch and handler to a matched fetch. It establishes the handwritten trap endpoint, exact boundary, clock schedule and controls for both trap targets.
- `ScalarAccessExactBoardMixedGeneratedObservedSafeTrace` combines generated typed rounds, observed typed rounds and cache-repairable rounds in one schedule. The relaxed replay preserves final memory and establishes safety for each corresponding observation.
- `ScalarAccessExactBoardEcallTypedRound` packages the matched ECALL fetch and trap into a clocked typed RAM round and preserves cache coherence and controls.
- `ScalarAccessExactBoardEcallTypedRoutedConnector` relabels the typed ECALL round with the transactions from an independently served source bus step and identifies the entire source hart endpoint.
- `ScalarAccessExactBoardEcallActualRoutedRound` identifies an independently supplied generated Machine-mode ECALL and its actual routed source event. It derives the trap guards from reachability and retains the actual generated state, trace and final memory and the actual source hart and transactions.
- `ScalarAccessExactBoardMixedGeneratedObservedStoreSafeTrace` instantiates the repairable tag with the actual generated STORE matcher. It retains each supplied Sail result and transfers per-round safety for schedules that also include generated typed and observed typed rounds.
- `ScalarAccessBoardExactPmaAlignedLoadReplayWithControls` exposes the preserved board controls from a matched aligned LOAD in addition to its clocked retirement, exact boundary and unchanged RAM.

`ScalarAccessExactBoardSoftwareTrapApertureClassify` checked in `resume-software-trap-aperture-4.log`. The exact routed source ECALL/EBREAK classifier now requires RAM-aperture evidence only for the actual event. It derives the fixed direct-RAM fetch reflection internally and exposes the actual I-cache and trap endpoint for arbitrary input privilege and translation mode.

The scratch cold reset composition `ScalarAccessExactBoardResetIntegerFenceAluResidueClosedWithPreload` checked in `resume-fence-cold-preload-1.log`. The exact import prelude of the concrete NoMem FENCE.I provider must precede the cold wrapper's transitive imports in this environment. Promote the concrete provider dependencies and closure to the production proof roster after checking the production equivalents.

`ScalarAccessExactBoardGeneratedStoreRepairableReplaceSource` checked in `resume-generated-store-relabel-8.log`. It labels the same independently generated Sail STORE result with the independently served handwritten retirement transactions followed by its drain. It preserves the full handwritten commit endpoint and the repairable boundary. `ScalarAccessExactBoardStoreRouteLowBound` checked in `resume-route-low-bound-4.log`: a successful exact-board request starting at or above the RAM base lies entirely in RAM. Successful translated STORE event traces still need range evidence for the page-table reads and each fragment or drain transaction.

`ScalarAccessExactBoardStoreRoutedApertureClassify` checked in `resume-store-aperture-classify-1.log`. It inverts an independently served actual STORE under its RAM-aperture evidence and returns the direct source fetch and data suffix at the exact routed body RAM, with the actual cache and hart endpoint. It works for translated and bare accesses. `ScalarAccessExactBoardSoftwareTrapApertureTypedRound` checked in `resume-software-trap-aperture-typed-1.log` for ECALL and EBREAK, preserving the typed round and replacing its observation with the actual routed event and complete trap endpoint. The trace form of the successful request lower-bound criterion checked in `resume-route-low-bound-5.log`.

The production cold reset FENCE.I composition is checked and rostered. The five modules are `ScalarAccessBoardFenceIDecodeCompleteFocusedNoMem`, `ScalarAccessExactBoardBareFenceIFocusedDecodeProfile`, `ScalarAccessExactBoardBareFenceIForwardRoundCore`, `ScalarAccessExactBoardBareFenceIResidueProviderConcreteNoMem` and `ScalarAccessExactBoardResetIntegerFenceAluResidueClosed`. The two residue branches (PC modulo 4 equal to 0 or 2) use one common forward round. The public closure constructs the generated schedule and transfers relaxed source safety for the certified cold four-family program. Production logs are `resume-fence-promote-core-2.log`, `resume-fence-promote-provider-1.log`, and `resume-fence-promote-cold-1.log`.

`ScalarAccessExactBoardGeneratedStoreApertureReplaceSource` checked in `resume-generated-store-aperture-relabel-2.log`. It derives the canonical direct fetch from the independently supplied generated fetch, then classifies the actual routed source event without a Machine-mode or bare-fetch premise. The typed round preserves the original Sail result and the exact source observation and committed hart. It still takes a Machine PMM premise, aperture of the actual event, and the STORE route guard.

`ScalarAccessSourceRamTransactionAperture` checked in `resume-ram-transaction-aperture-3.log`. Successful direct-RAM traces yield per-request aperture facts, including successful translation walks and the W1 buffer drains between and after split STORE fragments. `ScalarAccessSourceServedTranslationWitness` checked in `resume-served-translation-witness-2.log`. A successful served translation from fixed RAM determines the physical address and TLB for every other served trace of the same access.

`ScalarAccessExactBoardResetConcreteComputeEbreak` checked in `resume-reset-concrete-compute-ebreak-1.log`. It instantiates the four concrete cold compute adapters, constructs the terminal generated EBREAK round at the final prefix PC and clock index, and transfers the combined execution to the relaxed source with tagged terminal trap and complete endpoint. It takes the final EBREAK fetch-head certificate.

`ScalarAccessExactBoardStoreRepairRouteWitness` checked in `resume-store-route-witness-2.log`. For a successful matching fetch, one served translation suffices to establish the universal aligned or single-fragment STORE route guard. A split STORE uses two served translations, with the second starting from the RAM after the low fragment commits.

`ScalarAccessExactBoardSpecialControlGeneratedReachable` checked in `resume-special-control-reach-2.log`. The generated-only admission covers pending interrupts, WFI entry and WFI idle. Reset reachability provides interrupt vector, EPC and SD guards. WFI idle keeps its explicit PMM premise.

`ScalarAccessExactBoardGeneratedStoreWitnessRound` checked in `resume-generated-store-witness-round-1.log`. It composes the concrete served-translation witness with the actual generated and routed source STORE, preserving the committed RAM, complete source hart and actual transaction sequence through cache repair.

`ScalarAccessExactBoardSoftwareTrapGeneratedApertureRound` checked in `resume-software-generated-aperture-3.log`. It matches independently generated ECALL and EBREAK macro steps to independently served handwritten events at Machine and Supervisor trap targets, keeping the complete source endpoint and exact transaction list. It uses the canonical raw encoding and RAM aperture of the actual event.

`ScalarAccessSourceAlignedStoreWitness` and `ScalarAccessSourceRoutedStoreRangeBridge` checked in `resume-aligned-store-witness-5.log` and `resume-routed-store-range-bridge-5.log`. An actual successful aligned STORE whose transaction trace lies in RAM yields its translation, PMP and PMA checks, and exact buffer enqueue. The aligned, singleton and split source helpers recover the served translations from the routed RAM traces. In the split case the high walk starts after the low fragment commits. The misaligned helpers take a nonempty output buffer.

`ScalarAccessSourceRoutedStoreNonempty` and `ScalarAccessExactBoardStoreRepairWitnessFromSource` checked in `resume-source-routed-store-nonempty-3.log` and `resume-store-repair-witness-from-source-3.log`. A successful RAM-served STORE yields the concrete route witness for all three access cases. Positive fragment lengths and byte coverage establish nonempty output in the misaligned paths. No separate store-buffer output hypothesis is needed.

`ScalarAccessSoftwareTrapDecodeInversion` checks that any successful base decode of ECALL or EBREAK determines its canonical raw word. The SYSTEM decoder split accounts for the SFENCE.VMA fallback.

`ScalarAccessExactBoardGeneratedStoreServedRound` checked in `resume-generated-store-served-round-2.log`. Under the admission and RAM-aperture conditions, an actual Sail STORE fetch and an actual routed handwritten retirement suffice to match the complete committed handwritten hart, final RAM and exact event-plus-drain trace. The proof derives both the direct matched fetch and the concrete STORE route witness, then establishes the repairable boundary.

`ScalarAccessExactBoardLoadRoutedApertureClassify` and `ScalarAccessSourceAlignedLoadWitness` checked in `resume-load-aperture-classify-3.log` and `resume-aligned-load-witness-9.log`. The classifier extracts an actual RAM-served source fetch and data suffix, preserves RAM and identifies the full retired hart. For aligned LOAD the served transactions supply the translation, PMP check, RAM range and exact loaded bytes.

`ScalarAccessExactBoardGeneratedAlignedLoadServedRound` checked in `resume-generated-aligned-load-served-2.log`. The aligned LOAD theorem matches an independently supplied generated Sail execution to a RAM-aperture routed handwritten retirement. It preserves the exact event transactions and the complete source hart at the clocked boundary. It derives the data route from the actual source execution and applies to both bare and translated LOAD.

`ScalarAccessSourceServedReadFragmentBytes` and `ScalarAccessExactBoardGeneratedSplitLoadServedRound` checked in `resume-served-fragment-bytes-1.log` and `resume-generated-split-load-served-3.log`. For a successful translated LOAD across two pages, the actual source event provides both translations, the permission and RAM bounds of each fragment, and their exact bytes. The paired round retains the actual generated state and trace, the original source transactions and the complete retired hart, with unchanged RAM.

`ScalarAccessExactBoardSoftwareTrapGeneratedApertureRaw` checks the generated and routed ECALL and EBREAK rounds directly from a fetched base word and its source decoder result. Decoder inversion supplies the canonical word for each trap.

`ScalarAccessSourceFetchSuccessTrace`, `ScalarAccessSourceSuccessfulBusResponses` and `ScalarAccessSourceRetirementBusResponses` show that every bus response emitted by a handwritten retirement is successful. This includes instruction fetch and translation, scalar integer and FP loads and stores, and the explicit LR, SC and AMO transactions. `ScalarAccessExactBoardRetiredBusLowBound` combines this fact with the actual board route so that a lower bound on each request address implies that the complete request is in RAM.

The STORE lower-bound adapter is checked in
`ScalarAccessExactBoardGeneratedStoreServedRoundLowBound`. The source-only
`ScalarAccessExactBoardBaseAluRoutedApertureClassify` is checked as well. It
converts the actual routed event to a RAM trace before running the generic
BaseALU classifier and equates the TLBs using coherent fetch observations.

`ScalarAccessExactBoardGeneratedMisalignedSingleLoadServedRound` checked in
`resume-generated-misaligned-single-load-7.log`. The singleton fragment
round joins the actual generated fetch and source event, preserving the
complete source endpoint, exact transactions, RAM and board controls.

`ScalarAccessExactBoardGeneratedLoadServedRound` and
`ScalarAccessExactBoardGeneratedLoadServedRoundLowBound` check a single
raw-decoder interface for every successful RAM-served base LOAD shape.
The lower-bound theorem uses the actual routed retirement to recover the
aperture. `ScalarAccessExactBoardGeneratedBaseAluServedRound` checked in
`resume-generated-basealu-served-3.log`, using source fetch and I-cache
determinism to pair the complete actual endpoints and transaction label.

`ScalarAccessBoardExactPmaActualCompressedFetchMatch` and
`ScalarAccessExactBoardGeneratedCompressedEbreakServedRound` are checked.
For compressed EBREAK, the actual generated fetch and actual routed source
trap recover the full trapped source hart, keep the exact transactions and
agree with the generated Sail endpoint. The reachable profile supplies the
trap controls, with no machine-mode or bare-fetch hypothesis.

`ScalarAccessExactBoardObservedLoadServedRoundLowBound` checks the same
exact routed LOAD match from typed Sail retirement bits, using those bits
to recover the actual fetch and active hart. The per-request RAM lower
bound suffices for the actual source event. The analogous lower-bound
adapter with an explicit fetch is also checked for BaseALU in
`ScalarAccessExactBoardGeneratedBaseAluServedRoundLowBound`.

`ScalarAccessExactBoardObservedBaseAluServedRoundLowBound` and
`ScalarAccessExactBoardObservedStoreServedRoundLowBound` are checked.
Both derive the actual generated fetch from a typed base retirement and
use the request-address lower bound to discharge the routed RAM aperture.
The STORE theorem retains its Machine PMM premise and includes the
committed source endpoint.

`ScalarAccessExactBoardObservedCompressedEbreakServedRound` and
`ScalarAccessExactBoardSoftwareTrapObservedApertureRaw` are checked.
The typed Sail trap observations supply the generated fetch for compressed
EBREAK, base EBREAK, and ECALL. The proofs preserve the independent routed
source labels and exact endpoints on the RAM aperture.

`ScalarAccessExactBoardBranchUpperRoutedApertureClassify` is checked.
The source classifiers recover the full retired hart and original source
fetch trace for branch and upper-immediate retirements on the RAM aperture.

`ScalarAccessExactBoardGeneratedBranchServedRound` and
`ScalarAccessExactBoardObservedBranchServedRoundLowBound` are checked.
The canonical branch encoding fixes the fields. Typed Sail retirement
recovers its actual fetch. The independently routed source step supplies
the original event transactions and complete branch endpoint for both
taken and fall-through cases.

`ScalarAccessSourceSoftwareTrapBusResponses` checks that any handwritten
synchronous trap with cause 3, 8, 9 or 11 emits only nonfaulting
transactions. The proof excludes these causes from direct and translated
memory faults, including fragmented accesses, and uses successful
instruction fetch for ECALL and EBREAK. The checked
`ScalarAccessExactBoardSoftwareTrapBusLowBound` derives the full RAM
aperture for such an event from its actual route and request lower bounds.

`ScalarAccessSourceRoutedJumpClassifier` recovers the actual source fetch
and complete JAL or JALR retirement from a coherent canonical fetch and
the actual route. `ScalarAccessExactBoardGeneratedJumpServedRound` and
`ScalarAccessExactBoardObservedJumpServedRoundLowBound` check the exact
generated and observed base jump rounds. The typed observation supplies
the actual Sail fetch, and per-request address lower bounds suffice to
establish the source RAM aperture.

The checked `ScalarAccessExactBoardResetConcreteComputeEbreak` now
derives the terminal EBREAK fetch head from the folded reset state, the
final word, halfword alignment and the four-byte RAM window. Its
`scalar_exact_board_reset_concrete_compute_then_ebreak_from_final_word` wrapper
uses the resulting fetch head in the paired reset schedule.

`ScalarAccessExactBoardObservedSoftwareTrapLowBound` checks the
typed-observation adapters for ECALL, EBREAK and C.EBREAK. They derive
the RAM aperture from the actual routed request-address lower bounds
and retain the exact trapped hart and source event.

`ScalarAccessSourceRoutedFenceClassifier` recovers the actual source
FENCE or FENCE.I fetch, its RAM trace, and the complete retirement
endpoint. The classifier preserves the fetched I-cache for FENCE and
uses the empty cache for FENCE.I.

`ScalarAccessExactBoardGeneratedCJumpServedRound` and
`ScalarAccessExactBoardObservedCJumpServedRoundLowBound` check C.J on the
RAM aperture. The typed retirement supplies the actual 16-bit Sail
fetch. The independently routed source step supplies the original
transactions and the complete two-byte jump retirement state.

`ScalarAccessExactBoardGeneratedFenceServedRound` and
`ScalarAccessExactBoardObservedFenceServedRoundLowBound` pair actual
retirements for the canonical FENCE.I, FENCE RW and FENCE.TSO encodings.
The paired round preserves the independently routed source event and
matches the full endpoint after the instruction-cache effect and clock tick.

`ScalarAccessSourceRoutedMulDivClassifier` classifies actual source RV64M
and word-width multiply/divide retirements on the RAM aperture. It recovers
the actual fetch, keeps the request trace, and identifies the retired hart
including the destination register update.

`ScalarAccessExactBoardGeneratedMulDivServedRound` and
`ScalarAccessExactBoardObservedMulDivServedRoundLowBound` check the
corresponding generated and observed RV64M rounds against the actual
source event. The observation wrapper obtains the actual base fetch and
establishes the RAM aperture from request address lower bounds.

`ScalarAccessExactBoardGeneratedCBranchServedRound` and
`ScalarAccessExactBoardObservedCBranchServedRoundLowBound` check C.BEQZ and
C.BNEZ on the RAM aperture. Both branch directions preserve the actual
independently routed source event and match the full retired hart and cache.
The observation wrapper obtains the 16-bit fetch and derives the aperture
from the actual source request address bounds.

`ScalarAccessExactBoardSpecialControlMmioReplay` lifts RAM outcome
matchers to the MMIO trace schedule. From exact reset it replays inputs
admitted by the generated pending-interrupt or WFI matcher or by a given
MMIO matcher. The result retains the ordered source observations, final
boundary and memory equality, and gives a relaxed-board execution.

`ScalarAccessExactBoardGeneratedUpperServedRound` and
`ScalarAccessExactBoardObservedUpperServedRoundLowBound` check LUI and
AUIPC against the independently routed source retirement. The exact round
includes the destination register writeback and the actual source bus label.

`ScalarAccessExactBoardGeneratedFenceModesServedRound` and
`ScalarAccessExactBoardObservedFenceModesServedRoundLowBound` cover
canonical FENCE words for every mode, predecessor mask and successor mask.
They preserve the actual routed source event and the fetched I-cache.

`ScalarAccessBoardExactPmaGeneratedMscratchModify` matches generated
MSCRATCH read-modify-write outcomes and replays schedules admitted by
that matcher from exact reset. The replay yields the final exact board
boundary, preserves Machine PMM, and supplies a relaxed-board trace.

`ScalarAccessExactBoardGeneratedFenceIRawServedRound` and
`ScalarAccessExactBoardObservedFenceIRawServedRoundLowBound` cover every
word decoded as FENCE.I by the source, including ignored instruction
fields. Both rounds preserve the actual routed source bus label and
establish an empty instruction cache at the exact retired endpoint.
The observation theorem derives the RAM aperture from the source
request address lower bounds.

`ScalarAccessExactBoardIntegerSpecialMmioReplay` composes the checked
integer and control RAM matchers, generated interrupt and WFI matchers,
and generated MSCRATCH read-modify-write with any accepted MMIO matcher.
A single schedule can interleave these rounds from exact reset and retains
the ordered source observations, final memory and exact boundary in the
relaxed-board replay.

`ScalarAccessExactBoardGeneratedCIndirectJumpServedRound` and
`ScalarAccessExactBoardObservedCIndirectJumpServedRoundLowBound` cover
C.JR and C.JALR with a nonzero source register. The round preserves the
original routed bus transactions and matches the exact retired endpoint,
including the masked indirect target and the C.JALR link address.
The observation wrapper obtains the compressed fetch from the actual
Sail retirement and derives the RAM aperture from request lower bounds.

`ScalarAccessBoardExactPmaMmioRelaxedTrace` turns any checked mixed RAM/MMIO
schedule into an ordered relaxed trace certificate. For each round it
replays the original bus transactions with relaxed hart steps, reaches the
exact post-hart, and supplies relaxed-board reachability between the same
clocked boundaries. The schedule retains the original projected MMIO
observations.

`scalar_exact_board_replay_integer_special_mmio_with_relaxed_trace_from_reset`
applies that trace result to the mixed integer, control, MSCRATCH and MMIO
replay. From cold reset, it supplies the original bus transactions for every
round, the relaxed board path, and the final exact invariant with Machine PMM
disabled and Sail/source memory equality.

`ScalarAccessBoardExactPmaGeneratedSoftwareTrap` checks the RAM outcome
matchers for generated ECALL, EBREAK and C.EBREAK dispatch prefixes. It
derives the trap label using the checked observed matcher and keeps the
exact source macro and clock boundary.

`ScalarAccessBoardExactPmaMmioOutcomeSailRelaxed` identifies an independent
Sail schedule and its outcome labels with a typed mixed RAM/MMIO replay.
Schedule determinism aligns every boundary and the final memory. Outcome
uniqueness aligns the labels with the source observations, and the relaxed
certificate retains the original transactions.

`scalar_exact_board_reset_concrete_compute_ebreak_endpoint` checks the
cold-reset branch/compute/EBREAK schedule with precise final trap CSRs.
Both the source and Sail endpoints report the aligned breakpoint PC
in mepc, cause 3 in mcause, and the fault PC in mtval. The source control
flow targets PC zero from the unchanged reset mtvec.

`ScalarAccessExactBoardSoftwareTrapMmioReplay` composes generated ECALL,
EBREAK and C.EBREAK rounds with integer and control rounds and the
checked labelled MMIO matcher. From cold reset it yields a typed mixed
schedule with Sail outcome labels, preserved source transactions, and the
exact final boundary with Machine PMM disabled and matching memory.

`ScalarAccessBoardExactPmaMmioRelaxedCut` splits a typed mixed schedule at
any round index. Both parts have matching Sail outcome labels and relaxed
replays of the original transactions, with a shared boundary and memory.

`ScalarAccessBoardExactPmaRelaxedPrefixSafety` transfers a safety property
proved on relaxed transaction traces to every boundary of an admitted
mixed Sail schedule from reset. One observation list matches the Sail
outcome labels and supplies all transaction prefixes, including the empty
and full schedules.

`ScalarAccessExactBoardWfiWakeGeneratedMatcher` converts the generated
sampled pending-interrupt decision on a waiting hart to a typed WFI wake
round. The source macro has an empty transaction list, the same observed
wake outcome as Sail, and the exact clocked post-boundary. The generated
special-control union can now include wake along with entry, idle and
pending-interrupt rounds.

`ScalarAccessExactBoardResetEcallMatchedFetchProvider` derives the actual
Sail and source ECALL fetch from the reset RAM image. It covers both
four-byte-aligned PCs and PCs at residue two, with the original fetch
transactions and the exact callback match needed by the trap suffix.

`ScalarAccessExactBoardMemoryAtomicTrapMmioReplay` composes ordinary RAM
accesses and raw decoded data traps, typed LR/SC/AMO, fetch faults,
MRET/SRET retirements or illegal traps, and generated WFI wake with the
existing integer, software-trap and MMIO replay. Its cold-reset theorem
preserves the original round transactions and Sail outcome labels and
returns the exact final boundary and matching memory.

`ScalarAccessBoardExactPmaFpMmioReplay` extends the mixed matcher under
`SailFloatOps` with observed floating-point classification, comparison,
moves to integer registers and the supported register-only operations.
For FEQ, FLT and FLE the backend agreement follows from the model's
`SailFloatOps` instance.

`ScalarAccessBoardExactPmaIllegalBaseFromFetch` matches observed base
fetches when both decoders classify the word as illegal. It preserves the
actual fetch transactions and proves the corresponding illegal-instruction
trap and final boundary. The reserved word `0x6b` discharges both decode
premises by computation.

`ScalarAccessExactBoardResetComputeEcallSuffix` uses the reset ECALL
fetch provider after a certified compute prefix. Its image premise is over
the original RAM at the folded hart, justified at the prefix endpoint by
the replay memory equality.

`ScalarAccessExactBoardMixedObservedReplay` composes the labelled RAM/MMIO,
floating-point register, base illegal, and compressed profiles into one cold-reset
replay for `SailFloatOps`. Compressed memory and illegal-instruction branches
carry the original source transactions. The schedule theorem retains the ordered
Sail outcome labels, the final exact boundary and memory, and the relaxed replay.

`ScalarAccessExactBoardGeneratedCAddiServedRound` derives the exact C.ADDI
round from the actual routed source fetch and generated retirement. It
preserves the source transactions and clocked boundary, with cache
coherence and controls.

`ScalarAccessExactBoardResetBranchComputeFoldEcall` proves that machine
ECALL following the reset compute fold enters at PC zero with MEPC equal
to the aligned folded PC, MCAUSE equal to 11 and MTVAL equal to zero.

`ScalarAccessBoardExactPmaFpBinaryOutcome` preserves the exact board
controls through FADD, FSUB, FMUL and FDIV rounds. The
`ScalarAccessBoardExactPmaObservedFpBinary` matcher derives the actual
fetch and absence of an interrupt from the typed Sail retirement. Its
guard uses the fetched encoding, FP enable and the original FCSR
rounding mode. Replay uses `SailFloatOps` and returns the original fetch
transactions, Sail retirement outcome and clocked boundary.

`ScalarAccessBoardExactPmaObservedFpMinMax` supplies the same observed
retirement and control-preserving replay for FMIN and FMAX in both
precisions. Its guard requires FP enable and the fetched encoding.

`ScalarAccessBoardExactPmaObservedFpSqrt` and
`ScalarAccessBoardExactPmaObservedFpFma` apply the observed retirement
matcher to both FSQRT precisions and all four fused multiply-add
families. The results include accrued FP flags, the original fetch
traffic, and the precise clocked boundary and board controls.

The checked mixed observed cold-reset profile also admits FADD, FSUB,
FMUL, FDIV, FMIN, FMAX, FSQRT and fused multiply-add. The specialized
prefix-safety corollary lifts safety from relaxed transaction traces
to all Sail boundaries using one common sequence of round observations.

`ScalarAccessBoardExactPmaObservedFpPrecision` derives the round from
observed FCVT.S.D or FCVT.D.S retirement with the fetched encoding,
enabled FP extensions and rounding from the incoming FCSR. The mixed
cold-reset replay now includes these conversions. Its prefix-safety
corollary derives the round labels from the admitted schedule itself.

`ScalarAccessBoardExactPmaObservedFpToInt` obtains the actual fetch
and dispatch selection from an observed retirement. It derives the
generated decoder run for FCVT to each signed or unsigned 32-bit or
64-bit integer format from either FP precision, including preservation
of cache coherence when the destination is x0.

`ScalarAccessBoardExactPmaObservedFpFromInt` proves FCVT from each signed
or unsigned 32-bit or 64-bit integer format to either FP precision. It
derives the generated decoder run at the actual fetch state and preserves
the accrued flags and exact board controls.

The unified observed cold-reset replay includes both FP/integer conversion
directions, the all-address, selected and denied SFENCE.VMA paths, and
the labelled memory, CSR and MMIO profile. This permits CSR writes that
enable FP within the same schedule that executes the conversions. The
replay and all-prefix safety corollaries use the same Sail observations.

`ScalarAccessRawFpMemoryEncoding` checks source decoding of FLW, FLD, FSW
and FSD directly from the raw opcode and width fields.

`ScalarAccessBoardExactPmaObservedAsynchronousOutcome` derives the selected
source interrupt from the observed Sail trap label and proves exact
one-tick replay with an empty transaction list and equal memory. The
mixed cold-reset replay includes this observed interrupt path.

`ScalarAccessBoardExactPmaObservedBitmanip` uses the real fetch and
dispatch selected by the Sail retirement. Each case in `R_scalar_bitmanip`
replays with an equal retirement label, unchanged RAM and preserved
board controls. Admission still requires a generated decoder run for the
observed encoding.

The mixed cold-reset replay now includes observed bitmanip retirement
alongside the interrupt, FP conversion, SFENCE.VMA, and CSR/MMIO cases.

`ScalarAccessFpLoadExecution` and `ScalarAccessFpStoreExecution` connect
the generated FLW/FLD and FSW/FSD bodies to the shared Sail virtual-memory
operations, including access errors. `ScalarAccessFpLoadValue` relates
successful FP load writeback to the source destination register and FS
state, including FLW NaN-boxing.

`ScalarAccessExactBoardResetComputeEcallEndpoint` appends an actual
singleton ECALL schedule to the checked cold-reset compute fold. Its
endpoint checks PC, MEPC, MCAUSE and MTVAL under the stated alignment
and EPC legalization premises.

`ScalarAccessBoardExactPmaFpAlignedLoadBody` reflects an actual aligned
FLW or FLD on RAM into the source translation, ordered bus transactions,
loaded bytes, FPR write and FS update. It lifts the result to
`run_hart_active` given the matched generated fetch and decode. Its
error branch retains the actual virtual-read error.

`ScalarAccessBoardExactPmaFpAlignedLoadSource` obtains the labelled
source retirement from the matched fetch and reflected load with an
empty store buffer. With the successor PC and counter gates, it proves
the final clocked hart relation and unchanged RAM.

`ScalarAccessFpLoadDecode` runs the generated FLW, FLD, FSW and FSD decoders for
symbolic instruction fields and discharges the FP width guard from
the source FS state and Sail MISA fields.
`ScalarAccessBoardExactPmaFpAlignedLoadAgreement` joins the actual
sampled and clocked Sail macro to the labelled source retirement,
including the fetch and data bus sequence and final hart relation.
It assumes matched fetch/decode, RAM routing, and the successor
PC and counter gates, and retains the actual virtual-read error branch.
`ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment` gives the next
fault layer: with a singleton aligned FP access range, an actual FP
`vmem_read` error decomposes into one translation/read fragment. Its
`scalar_exact_board_fp_aligned_load_error_classifies` theorem feeds that
fragment to the exact-board translation error reflector and returns either
a Sv39 translation fault with its page-table walk transactions or the
physical access-error subruns. The proof compiles with
`/tmp/opencode/rocq.sh -time`; it does not yet close the surrounding source
macro as an observed trap. Its translation branch now also exposes the
outer `with_excinst_offset` result and final-state equality, the exact
`Trap(register_lookup sail_priv_reg s, context, sail_pc s)` constructor and
exception label, and the canonical address-exception kind and context
obtained from the Sv39 walk. It also exposes the successful `translateAddr`
fault run, the direct Sv39
fault plus walk bus projection, and the aligned `load_scalar_using`
`LoadFault`. The aligned source-data lemma uses
`scalar_virtual_load_translation_fault_agrees`, including the active
virtual-memory run and singleton virtual range. The physical-read branch
exposes the same outer `with_excinst_offset` relation, while retaining the
physical read, fault-address, and `memory_exception` subruns.
`ScalarAccessSourceFpStoreRetirement` lifts a served source FSW/FSD
write to a labelled source macro with the ordered store-buffer drain.
`ScalarAccessSourceFpLoadFault` now provides the corresponding labelled
source FLW/FLD fault step from a served `LoadFault`, preserving the fetch
and data transaction order and accounting for the drain after trap entry.
Its source label carries the exact trap exception code and fault address;
the checked aligned-load classifier supplies that `load_scalar_using`
premise in its translation-fault branch.


`ScalarAccessBoardExactPmaFpAlignedStoreBody`,
`ScalarAccessBoardExactPmaFpAlignedStoreMacro`, and
`ScalarAccessBoardExactPmaFpAlignedStoreAgreement` connect the actual
aligned FSW and FSD executions to the labelled source retirement.
The source writes the FPR payload after translation and drains its store
buffer. In the successful case, both sides agree on the final RAM and
clocked hart. The macro agreement retains a virtual-write error case.

`ScalarAccessBoardExactPmaRamRetirementFinish` builds an exact board
endpoint from an actual clocked Sail retirement, a successful labelled
source RAM macro, and the final board frame. It accepts both read and
write RAM endpoints.

`ScalarAccessBoardExactPmaObservedFpAlignedLoadSchedule` and
`ScalarAccessBoardExactPmaObservedFpAlignedStoreSchedule` add aligned
FLW, FLD, FSW and FSD retirements to `ScalarAccessExactBoardMixedObservedReplay`.
They recover the matched fetch from the actual Sail retirement and retain
the fetch, translation and data transaction order. The admission requires
enabled FP state, a single clock tick, a legal paging and PMP profile,
disabled pointer masking, alignment and a data route into RAM. The exact
store round also requires cache coherence after the write.

For FSW and FSD that may overwrite cached instruction bytes,
`scalar_exact_board_observed_fp_aligned_store_repair_matcher` retains
the exact pre-repair source/Sail endpoints and transaction label, then
uses the existing silent I-cache repair to reestablish the invariant.
`scalar_exact_board_integer_or_fp_store_repair_matcher` provides the
same repair interface for integer and floating stores in one schedule.
`ScalarAccessFpDisabledGuard` shows that FS = Off rejects both generated
FP memory widths regardless of MISA.F and MISA.D.

`ScalarAccessBoardExactPmaRoriGeneratedDecoder` checks the generated and
source decoders agree on raw RORI x5,x5,5 (`0x6052d293`). The generated
decode runs with an empty effect trace. `ScalarAccessBoardExactPmaObservedRori5`
specializes the observed bitmanip matcher to this concrete word and typed
source instruction. Its admission premise is exact observed raw instruction
bits plus board MISA; the generated decoder replay is built into the wrapper.
`ScalarAccessBoardExactPmaObservedBseti5` provides the same specialization for
BSETI x5,x5,5 (`0x28529293`), with the Zbs immediate relation and generated
decoder replay discharged from the concrete word.

`ScalarAccessBoardExactPmaObservedIllegalDecodeOrFpDisabled` connects an actual
noncompressed illegal Sail observation to the source trap. It covers both
an absent source decode and a decoded FP instruction whose source FS field
is off, given the corresponding generated decode run. The matcher
preserves the matched fetch transactions and checks the exact trap endpoint.

`ScalarAccessFpMemoryDisabledDecode` proves that the actual generated decoder
returns ILLEGAL for aligned or unaligned FLW, FLD, FSW and FSD encodings
when the FS width guard is false. `ScalarAccessBoardExactPmaObservedFpMemoryDisabled`
derives both the source FP-disabled dispatch and the generated decode run from
the observed raw opcode, width and original FS field. The mixed replay now
checks this trap branch alongside the FP RAM retirement branches.

`ScalarAccessBoardExactPmaObservedBitmanipImmediate` combines the observed
RORI, BSETI, BCLRI, BINVI and BEXTI concrete words, each with a checked generated
decode run. The mixed observed replay includes all five and the compressed ALU
field coverage from `ScalarAccessBoardExactPmaRvcAluSchedule`.
`ScalarAccessBoardExactPmaCAddiSchedule` constructs that coverage directly
from the actual C.ADDI observation's quadrant, funct3 and nonzero destination
bits. Its exact RAM matcher and the broader mixed observed replay passed Rocq.

`ScalarAccessSourceFpStoreFault` constructs the labelled FSW or FSD source
trap from a matched fetch and a served store fault. It retains the required
ordered drain when an earlier fragment has already buffered a write.

`ScalarAccessBoardExactPmaObservedRamTrapFinish` derives a silent board
schedule from a labelled RAM trap macro and matches the exact endpoint
of the actual Sail macro by determinism. The post-fetch frame supplies
the device, reservation, MISA.S and interrupt-bit facts for an active
translation fault.

`ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap` closes the
FLW/FLD trap endpoint when the reflected active step provides the actual
translated-fault context, aligned source load fault and served walk.
The source observation contains the fetch and page-table transactions
in order and the actual Sail macro ends with unchanged RAM.

`ScalarAccessBoardExactPmaObservedFpAlignedLoadTrapClassifier` starts from
an actual generated FLW or FLD trap and a matched noncompressed fetch. It
recovers either a served source translation fault and the exact clocked
trap boundary, or a served successful translation preceding the physical
read error. `ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrapSchedule`
uses served translation determinism to select the first branch on the
admitted fault route and preserves instruction-cache coherence. Both
modules passed Rocq. The shared trap finalizer also exports preservation
of the board control registers through the actual macro.

The stale PMP and register replay dependency paths were rebuilt through
`ScalarAccessExactBoardRegisterReplayBeforeInstruction`.

The FLW/FLD split RAM path now reflects the actual generated two-page read,
including both translation walks, the concatenated bytes, and width-specific
FPR writeback. `ScalarAccessBoardExactPmaObservedFpSplitLoadSchedule` derives
the Sail split from page geometry and matches actual retirement to an exact
clocked source macro, preserving instruction-cache coherence. The split load
body, source, active step, macro, exact endpoint and schedule passed Rocq.
The mixed replay lists the split FLW/FLD branch.

`ScalarAccessBoardExactPmaFpSplitStoreBody` passed Rocq for FSW/FSD across
two writable translated RAM pages. It takes both served RAM route bounds,
uses the first write's RAM image for the second page-table walk, and reflects
the generated write to the source buffer and its ordered drain.

The actual FSW/FSD macro, exact endpoint, normal schedule and repair matcher
for split RAM stores passed Rocq. The labelled source macro places the low
fragment's drain before the second translation and the high fragment's drain
after that walk. The normal admission preserves the fetched cache across both
writes, and the repair variant uses the existing silent cache-repair step.
The mixed replay lists the split store retirement branch.

The mixed observed replay compiled after the FENCE rebuild and admission
of split FLW, FLD, FSW and FSD and aligned FP load translation traps.
The single-fragment misaligned FLW/FLD body, source step, active step,
macro agreement, exact endpoint and matcher also passed Rocq. The matcher
covers bare and translated singleton ranges via the served RAM route and
preserves the fetched instruction cache.

Single-fragment misaligned FSW/FSD also passed from the actual generated
virtual write through the exact endpoint and schedule. Its source proof
constructs the accepted buffer and its ordered drain from the actual RAM
fragment. The mixed replay compiles with both singleton load and store
admissions. The combined repair matcher
`scalar_exact_board_observed_ram_store_repair_matcher` checks integer
store repair and aligned, misaligned singleton, and split FP store repair.

`ScalarAccessBoardExactPmaObservedFpSplitLoadLowTranslationTrap` matches
an actual FLW or FLD trap before any low-fragment data read. Its schedule
derives the exact Sail split from page geometry and builds the source
label from the fetch and served low-fragment fault walk. The theorem,
schedule and combined mixed observed replay passed Rocq. The trap route
retains a served source translation fault as an admission premise.

The high-fragment FLW/FLD translation trap and its schedule passed Rocq.
The low-fragment data read and its TLB update precede the high fault walk
in the source replay. The singleton FLW/FLD translation trap matcher also
passed and includes misaligned accesses that stay within one virtual range.
Both branches are admitted by the checked mixed observed replay.

The exact-board RAM trap finalizer also checks when the active instruction
leaves a different RAM image after a successful partial store.

`scalar_exact_board_fp_split_store_high_fault_from_walks` passed Rocq for
FSW/FSD. It derives the exact generated split write from served source
walks and checks that the high-fragment fault walk sees RAM after the low
fragment's bytes have committed. The source fault returns the low walk,
its completed store drain, and the high fault walk in order.

The high-fragment FSW/FSD translation trap now matches the actual observed
macro, with an exact final boundary over the partially written RAM. Its
schedule derives the split from page geometry and uses served direct walks
as premises. The active endpoint, schedule and mixed replay passed Rocq.
The source observation keeps the fetch, low walk, committed low store and
high fault walk in order, and reports the high-fragment virtual address.

The high-fragment FSW/FSD trap also passed with silent instruction-cache
repair after the partially committed store. This variant needs no
coherence premise for the low write and preserves the exact trap label
and memory image through repair. Both the combined store repair matcher
and the mixed observed replay passed against the shared round proof.

The high-fragment FLW/FLD PMP-denial body passed Rocq. It derives both
generated translations from served direct walks, accounts for successful
physical read bytes before the denial, and preserves the final TLB and RAM
in the source load-fault relation.

The observed high-fragment FLW/FLD PMP and PMA trap schedules passed Rocq
and are included in the mixed replay. The PMP trace retains the successful
high-fragment reads before denial. The PMA trace ends with the successful
high-fragment translation. Both use a shared active-macro fault proof that
matches the actual generated virtual read with the sourced witness by
determinism.

The low-fragment FLW/FLD PMP and PMA denials share a checked active-macro
endpoint and schedule. The replay ends on the first fragment and retains
the first translation's TLB update and any successful reads before denial.

The high-fragment FSW/FSD PMP and PMA denials now pass the mixed observed
replay and the store replay with silent instruction-cache repair. The
high page walk uses RAM after the low fragment commits. Its successful
translation updates the final TLB and its physical denial commits no
additional bytes. The trap address is the first denied virtual byte for
PMP and the high-fragment virtual address for PMA.

The paged misaligned singleton FLW/FLD PMP and PMA access traps pass the
observed schedule. The proof uses the served singleton translation and
compares the corresponding virtual-read fault against the actual Sail
macro, preserving the resulting TLB and any read events before denial.

The first-fragment misaligned FSW/FSD PMP and PMA physical traps pass
the observed schedule for both split and singleton virtual accesses,
including bare singleton accesses. The denied store preserves RAM and
reports the observed trap after the successful first translation.

Bare misaligned FLW/FLD PMP and PMA traps and translated aligned FSW/FSD
PMP and PMA traps now pass the observed schedules. Bare load replay
retains any successful bytes before a PMP denial. Translated aligned store
replay retains the served walk and resulting TLB, with no committed write.

Bare aligned FLW/FLD and FSW/FSD PMP and PMA trap schedules also pass.
These aligned access faults report the original virtual address and
retain the original RAM and TLB. The combined store cache-repair
matcher passed with all three physical-denial schedules that cannot
commit a first fragment.

Byte and halfword floating memory encodings now pass exact observed
illegal-instruction replay with either value of FS. The generated decoder
skips both the unsupported floating width and the disabled vector
candidates for the shared opcode. The source rejects the same encoding,
and the mixed observed replay passed with this branch.

Translated aligned FLW to the SIG platform register passes the actual
generated macro, served source MMIO read, and exact final boundary. The
read emits one W4 SIG transaction after the served walk and writes
NaN-boxed zero. The labelled reset replay accepts this branch together
with base and compressed integer SIG loads. The combined labelled
reset corollary also accepts the existing mixed observed cases under
the slot 16 trace safety premise.

The actual FSW/FSD first-fragment translation trap matcher now passes
in mixed observed replay and RAM store cache-repair replay. It keeps
the served faulting walk and resulting TLB and has no committed write.
This covers aligned, misaligned single-page, and split-low geometry.

Translated aligned FSW to the SIG version register passes the actual
generated macro, source-labelled matcher, and mixed reset replay. The
source trace includes the successful page walk and one W4 SIG version
write carrying the low 32 bits of the source FPR. The retirement retains
the walk's TLB and preserves the SIG state.

Translated aligned FSW to the SIG platform register passes observed
replay for any payload accepted by the device. It preserves RAM and the
walk's TLB and updates the four SIG interrupt registers according to the
payload. Translated aligned FLW from the SIG version register returns
NaN-boxed 0x10001 through the generated macro and source transaction.
Both branches pass the combined source-labelled reset replay.

Translated aligned FLW and FLD with accepted CLINT reads pass the
generated execution body, actual observed macro, labelled source
matcher, and mixed FP MMIO reset replay. The bus label records the
served walk followed by the CLINT read of the corresponding width.
The proof preserves the resulting TLB and checks NaN boxing for FLW.

The routed FLW/FLD access-fault round now starts from a matched fetch
and an arbitrary-entry virtual load fault provider. It constructs the
actual generated trap and matches the served source label, the clocked
board step, and the final control registers and TLB.

The mixed observed replay includes checked translated aligned FLW/FLD
faults for CLINT PMP denial and rejected reads, SIG register rejection,
and PMA denial. CLINT and SIG rejection preserve the failed device
transaction. PMP denial at CLINT and PMA denial retain the served walk
with no device transaction.

The translated aligned SIG aperture PMP-denial matcher now passes in
mixed FLW/FLD replay. The actual generated load trap matches a source
label that retains the served translation walk and the updated TLB
without issuing a SIG bus transaction.

The generic routed floating load retirement theorem now composes a
checked virtual read provider with the actual generated FLW or FLD
execution. It matches the served bus label and clocked final boundary.

The boot ROM singleton and both translated memory fragments now pass
the labelled mixed reset replay. Each of the two fragments can read
independently from RAM or boot ROM. The proof checks the concatenated
bytes in the floating result, served walk order, final TLB and empty
MMIO projection.

The mixed reset replay also includes FLD with a RAM low word and a
CLINT high word, both on success and when PMP or the device rejects
the high word. The same-page SIG platform FLD fault checks keep the
first successful SIG read. The second word emits a failed bus
transaction only on device rejection. Both SIG faults report the
second virtual address.

The labelled mixed reset replay also passes FLD with a CLINT low word
and either a boot ROM or SIG version high word. The reverse boot
ROM-to-CLINT order passes on success and on a high-word CLINT fault.
The labels keep the order of the walks and data requests, and the
MMIO projection records the CLINT and SIG transactions in that order.

The generic observed FP load schedule now takes a checked memory provider
and carries its MMIO projection into the labelled retirement. Two more
split FLD cases use this schedule and pass mixed reset replay. A low CLINT
word followed by RAM projects one accepted CLINT read. A pair of CLINT
words projects both accepted reads in virtual-fragment order. The mixed
trap replay also covers aligned translated FLW and FLD rejected by PMP,
retaining the served walk and showing an empty MMIO projection.

Bare FP reads now pass the mixed labelled replay from reset. RAM and
boot ROM accept both aligned and misaligned single-range FLW and FLD.
Accepted aligned CLINT reads project exactly one device transaction.
Bare FLW at the SIG version and platform registers also projects one
word read with the exact returned value. All of these cases keep the
data TLB from the matched fetch entry and have no data page-table walk.

Bare aligned FLW and FLD rejected by the SIG or CLINT device now pass
mixed reset replay. The PMP-allowed branch records exactly the failed
read transaction, reports the original virtual address, and leaves
the fetched data TLB in place. The shared observed matcher uses a
checked virtual error provider for each of the two devices.

Bare FSW to the SIG platform register passes the mixed labelled replay
from reset. The matched round projects the exact accepted W4 payload,
carries the updated SIG state to the final boundary, and retains the
fetched TLB with no data page-table walk.

The same bare FSW matcher now covers the SIG version register.
It projects the accepted version-register store while preserving SIG
state, alongside the platform-register store that updates SIG state.
Both cases pass the mixed labelled replay using one observed matcher.

C.FLDSP now passes the labelled mixed replay from reset for bare RAM,
boot ROM and accepted aligned CLINT reads, plus paged singleton RAM
and boot ROM reads. The generated decoder checks Zcd and redirects
to the doubleword FP load. The source and Sail retirement paths share
the matched compressed fetch and advance the PC by two. The memory
cases project no device transaction and the CLINT case projects the
exact accepted W8 read. Paged cases retain the matched data walk and
its resulting TLB.

The mixed replay now also admits C.FLDSP with a paged accepted aligned
CLINT read and with two translated fragments across RAM or boot ROM.
C.FLD passes the same mixed replay for bare and paged singleton RAM or
boot ROM, bare and paged accepted aligned CLINT, and paged two-fragment
RAM or boot ROM. Its generated quadrant-zero decoder uses the prime
register fields and the Zcd guard. Both compressed loads advance by
two bytes and preserve the order of the matched walks and reads.

C.FSDSP and C.FSD now pass mixed reset replay for aligned RAM writes
in bare and paged mode. The shared compressed-store proof checks the
generated Zcd guard and ExecuteAs redirect and matches the exact W8
payload, data walk, updated translation cache, and two-byte retirement.
The RAM store repair union admits both instructions when the write
requires instruction-cache repair.

Both compressed stores also pass mixed reset replay and cache repair
for non-aligned RAM writes within one virtual fragment. Both instructions also pass mixed reset replay and cache repair for two
translated RAM fragments. The observed trace preserves the order of the
two walks and writes.

The broad mixed reset replay also accepts the checked BaseALU input
through its RAM-outcome matcher.

The translated aligned CLINT FSW/FSD one-step proof now checks in
`ScalarAccessBoardExactPmaObservedFpTranslatedClintStoreFromFetch.v`.
It replays the generated instruction and the source page-table walk followed
by the accepted native-width CLINT write, projects exactly that device write,
and carries the CLINT timer effect and final boundary through retirement.
The routed store-fault endpoint in `ScalarAccessBoardExactPmaObservedFpRoutedStoreFault.v` is checked
and accepts a failing body with a TLB-only register change.

The aligned translated CLINT FSW/FSD success schedule now checks. The
translated FSD SIG version-register width-fault schedule also checks.
It preserves the successful page walk and updated TLB, projects the rejected
W8 store when PMP allows it, and projects no device store when PMP blocks it.
Both branches match the generated store access fault and its virtual trap value.
Both schedule matchers are wired into the broad FP memory replay theorem.

The checked first-translation-fault body for FP loads covers a single virtual
fragment and a low fragment on a page split. It reproduces the generated
virtual read error with the original virtual trap address and unchanged
physical memory. The checked compressed execution proof
`ScalarAccessBoardExactPmaObservedRvcFpLoadFirstTranslationTrap.v` carries
that error through the actual two-byte fetch and generated ExecuteAs redirect
to the final trap boundary. Its schedule is in progress.

The checked split CLINT FLW/FLD trap core in
`ScalarAccessBoardExactPmaObservedFpClintHighTranslationTrap.v` covers an
accepted low-fragment CLINT word followed by a high-fragment translation
fault. The exact trace retains the device read and both page walks. The
trap boundary carries the updated translation cache and the high fragment's
virtual trap address. The source-labelled schedule is in progress.

The aligned CLINT FSW/FSD success observer and schedule now accept both
bare and paged effective addressing. The matched translation supplies the
physical address, resulting TLB, and trace in either mode. A bare direct
translation contributes an empty walk, so the exact device and timer
effects are shared by both modes.

The compressed split-store high-translation-fault core now checks in
`ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighTranslationTrap.v`.
It preserves the successful low-fragment write and its cache-repair evidence.
The generated report carries the original access address for its instruction
exception offset and the high fragment's virtual address for the trap value.
The schedule and repair adapters are in progress.

The compressed FP-load first-translation-fault matcher now checks and is
wired into mixed replay. The callback gives the actual compressed decode
and faulting translation after the exact fetch. The matcher reconstructs
the clocked source trap and preserves RAM and instruction-cache coherence.

The compressed FP-load virtual fault observer checks and preserves the
translation register frame after a successful low fragment. The checked
high-translation-fault core and matcher retain the low RAM read and both
walks, distinguish the original virtual address used for the instruction
exception offset from the upper fragment's trap value, and replay the
clocked trap boundary. Both compressed FP-load translation-fault
matchers are wired into the mixed replay.

The mixed replay now checks with the compressed FP first-translation
load and store faults and the split-load high-translation fault.
Checked compressed FP-load physical-fault matchers extend that replay
with paged misaligned single-fragment PMP/PMA denial and high-fragment
PMP/PMA denial after a successful low RAM read.

The mixed replay now checks for compressed aligned floating-point loads
rejected by PMP or PMA in bare mode and after translation. The paged
PMA case retains the page-table reads. The paged PMP case also retains
the permitted prefix of the physical read and uses the corresponding
virtual trap value. In all three cases the schedule preserves RAM and
instruction-cache coherence.

The CLINT low-fragment load followed by a high-fragment translation
fault now has a checked source-labelled matcher and is included in the
floating-point mixed replay from reset. Its source round keeps the
successful low CLINT read in the bus trace and carries the translated
state through trap entry.

The checked compressed split-store high-translation-fault scheduler now
feeds both the mixed replay and the instruction-cache repair schedule.
The repair schedule also accepts compressed first-translation store faults.
The exact mixed replay includes checked bare and paged native-width
C.FSD/C.FSDSP writes to CLINT, with the two-byte PC advance, exact
device write and timer state carried through the clocked round.

The floating-point mixed replay now also checks the compressed FS-off
exception path. The source decoding identifies a floating-point
instruction and the generated decoding produces C_ILLEGAL. The replay
uses the two-byte instruction's zero-extended bits as the illegal-trap
value, includes the exact fetch trace, and preserves RAM and cache
coherence.

The FS-off compressed matcher now derives the generated decoder result
directly. The checked decoder proof covers C.FLD, C.FSD, C.FLDSP and
C.FSDSP. It uses the FS field from the post-fetch relation and the
profile's misa.C setting. Mixed replay checks with this stronger
matcher and with paged split compressed FP loads whose first fragment
fails PMP or PMA protection. The latter preserves the walk and any
permitted physical read prefix in the exact source trace.

Mixed replay and FP store cache repair now check for three more
compressed floating-point store fault routes. Bare aligned PMP/PMA
denial keeps the fetch trace. Paged aligned denial also preserves the
successful translation walk and its TLB state. Paged split high-fragment
denial preserves the committed low RAM write, both translation walks
and the high-fragment trap value. The split cache-repair matcher handles
the low write's effect on instruction-cache coherence.

The FS-on compressed FP decoder now checks for C.FLD, C.FLDSP, C.FSD
and C.FSDSP. From the source decode and the exact-board fetch relation
it derives Sail's compressed decoder run, ExecuteAs redirect, and
misa.C setting. Fourteen FP matchers use this result, covering load and
store traps and the native CLINT store route. Their admissions still
identify the source access geometry, translation and protection route.

Bare misaligned C.FLD and C.FLDSP PMP/PMA denials now check in mixed
replay. The PMP branch preserves every served read in the permitted
prefix, and the PMA branch contributes no data bus transaction. Both
preserve RAM and cache coherence and use the exact two-byte fetch.

Mixed replay now covers C.FLD and C.FLDSP when the low fragment
successfully reads a native CLINT word and the high fragment fails Sv39
translation. The source labels preserve the low walk, the device read,
and the faulting high walk in order. The clocked trap preserves the
resulting translation cache and matches the high virtual trap address.

Bare and paged misaligned C.FSD and C.FSDSP single-fragment PMP/PMA
denials now check in mixed replay and FP store cache repair. The paged
path retains the translation walk. The split-low paged store denial
also checks through the cache-repair endpoint.

Aligned C.FLD and C.FLDSP CLINT load faults now check in mixed replay.
The paged PMP-denial route preserves the completed data walk. The
paged device-rejection route appends the failed W8 CLINT read to that
walk. The bare device-rejection route records the same failed W8 read
after the exact compressed fetch.

Mixed replay now covers aligned C.FLD and C.FLDSP SIG read rejection in
both bare and paged modes when PMP allows the request. W8 is rejected
by the device's W4-only load interface. The translated source label
retains the walk before the failed W8 read. Paged C.FSD and C.FSDSP to
the SIG version register also check, with the walk followed by a failed
W8 store when PMP allows the device request.

The mixed matcher now covers translated C.FLD and C.FLDSP when the
first W4 fragment reads CLINT and the second reads RAM. The label
preserves the two walks and reads in order. The aligned translated
SIG matcher handles both PMP outcomes from the same aperture premise.
It records the walk alone on PMP denial and appends the W8 device
rejection when PMP allows the request.

ScalarAccessExactBoardRegisterReplayFpMemory checks reset replay for
the mixed matcher with register-derived inputs and result-indexed
clocking. The actual-tick safety corollary carries a supplied relaxed
per-round invariant to the final related state and obtains safe MMIO
labels for the observed Sail outcomes. The mixed per-round admission
and result-tick alignment remain premises.

The bare aligned compressed SIG load matcher now also handles PMP
denial from the aperture premise. PMP denial contributes no data bus
transaction. PMP allowance retains the failed W8 SIG read.

The translated CLINT-low to SIG-high version read now checks in
mixed replay for C.FLD and C.FLDSP. The source records the native CLINT
word read followed by the SIG word read, with the respective walks.

The checked compressed split-load leaves cover two native CLINT
register reads, a native CLINT read followed by a boot-ROM read, and a
RAM or ROM read followed by a native CLINT read. Each leaf checks both
C.FLD and C.FLDSP against their actual compressed execution and
preserves the two translation walks in the source label.

The mixed matcher also checks the compressed split-load faults after
a successful RAM or ROM low read and a rejected CLINT high read, and
after a successful CLINT low read and a high PMP or PMA denial.
A CLINT device rejection contributes a failed high bus transaction
when PMP permits the request. A high protection denial retains the
completed low read and both walks.

Compressed FP loads with a RAM or ROM low word and a SIG version
high word check in mixed replay for both C.FLD and C.FLDSP.

The compressed memory-low CLINT-high fault matcher accepts the
width-parametric split plan. It retains a failed device transaction
only when the high fragment issues a CLINT request. The SIG version
fault matcher also preserves the successful RAM or ROM prefix, both
walks and any failed SIG request. The high protection matcher handles
PMA denial and memory PMP denial, including a partially completed high
read and its precise fault address.

For CLINT-low compressed loads, the SIG and boot-ROM high-fragment
matchers now derive the physical start address from the board aperture
and the translated second fragment's page alignment.

The source-labelled mixed replay and the synchronized register replay
with actual result ticks now cover C.FSD and C.FSDSP that commit the
low RAM fragment and then encounter a SIG version width rejection.
The proof preserves the committed RAM bytes, both translation walks,
and the failed SIG bus transaction. The common compressed store trap
proof handles the RAM update before the synchronous trap and clock
step. The aligned store trap reuses that proof with an unchanged RAM.

The same compressed RAM-low, SIG-high store matcher now covers native
and split PMP rejection, together with the nonstandard fragment
lengths. It keeps both translation walks and the completed RAM writes.
A denied fragment records the corresponding virtual fault address,
and a device failure retains the request that the board actually issued.
Mixed replay and register replay with actual result ticks both check.

The compressed routed store retirement bridge checks successful
execution with an updated RAM and routed board devices. It closes the
actual compressed decode and execution, source-labelled retirement,
and exact boundary after the clock tick.

The mixed replay and the synchronized register replay from reset now
also check C.FSD and C.FSDSP that commit the low RAM fragment and then
successfully write the high SIG fragment. The same replay theorems
include compressed FP loads with a successful low CLINT word followed
by a native-register rejection in the high CLINT fragment. That trap
retains the successful low read and the failed high bus transaction.

The translated high SIG store classifier checks every second-fragment
length from one to seven bytes. It derives the version register address
from the actual translation and aperture, and classifies the request
as a precise store fault or an allowed native W4 write.

The mixed replay and the synchronized register replay from reset
also check compressed FP stores with a committed low RAM fragment
and a high CLINT W4 store fault. A PMP denial retains both walks
and the committed RAM bytes, and a native CLINT rejection also
retains the failed high store transaction.

The mixed replay and the synchronized register replay from reset
now also check C.FSD and C.FSDSP that successfully write a low CLINT
word and then the high SIG version word. The replay derives the
translated SIG address from the aperture and keeps both device
transactions in order. The compressed store bridge also checks
retirement with a trailing RAM store-buffer drain. Its source trace
places the drain after the instruction's bus transactions.

Compressed C.FSD and C.FSDSP now also replay a committed low CLINT
word followed by a high translation fault, PMA rejection, CLINT
word rejection, or RAM or SIG PMP denial. The source preserves the
low device write when entering the trap and reports the precise
faulting virtual address. The CLINT rejection branch includes a failed
bus transaction only when PMP permits the attempted high request.
The mixed replay and the register replay with actual ticks from reset
check all five branches.

The mixed replay and the register replay with actual ticks from reset
also check compressed FP stores that commit a low RAM word and then
successfully write a high CLINT word. The classification theorem for
a successful low CLINT word derives its four-byte length and physical
register address from the source plan and translation. It constructs
the high walk and classifies its result as a fault, an allowed SIG word,
an accepted CLINT word, or an allowed RAM word.

`ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch` pairs a
served source compressed fetch with the generated fetch, including the
source's exact fetch transactions, post-fetch TLB, and instruction cache.
`ScalarAccessBoardExactPmaSourceRvcFpClintLowHighStoreFaultSchedule`
uses this match and a canonical addressed-write callback to derive the
actual generated synchronous trap and its source label. The callback
preserves the committed low CLINT word. For an upper RAM word denied by
PMP, `ScalarAccessBoardExactPmaTranslatedHighRamWordStoreFaultAddress`
proves that the reported virtual fault address is the upper fragment start.

The low CLINT and high SIG retirement branch now also has a source
admission predicate. A served source compressed fetch and both accepted
word translations suffice to derive retirement. The existing
observation-based entry uses the same step proof, and the mixed replay
and register replay with actual ticks accept the new source admission.

The five high-fault branches now share a source-classified matcher.
`ScalarAccessBoardExactPmaRvcClintLowClassifiedHighStoreFaultFromWalk`
constructs the addressed write from the two source walks and returns
the precise high-fragment virtual address. The classified schedule
derives the generated outcome without an observation premise and is
included in the mixed replay and the register replay with actual ticks.
The smaller source admission predicate records the served fetch and
the accepted low CLINT fragment, leaving the high walk to classification.

`ScalarAccessBoardExactPmaRvcFpRamLowSigHighStoreSourceRoute` matches
a compressed FP store with a served source fetch, a served low RAM
fragment, and a high translation into the SIG aperture. It classifies
the high write and derives either retirement or the precise
store-access trap. Both paths preserve the low RAM write and retain
the fetch, walk, drain, and device transactions in source order. The
admission includes preservation of instruction-cache coherence across
the low RAM write. Rocq checked the matcher, mixed replay, and register
replay with actual ticks from reset.

`ScalarAccessBoardExactPmaRvcFpRamRamStoreSchedule` derives retirement
when both fragments of a translated compressed W8 FP store write RAM.
It handles every two-page split length and retains both translation
walks and both buffer drains in order. The admission requires the final
RAM bytes to preserve the coherent instruction cache. The 4+4 source
matcher derives the low route and, after a successful low fragment,
the high route, covering RAM, CLINT and SIG destinations and the
corresponding traps. Its coherence premises apply to the RAM writes.
Both matchers passed mixed replay and register replay with actual ticks
from reset.

`ScalarAccessBoardExactPmaRvcFpRamLowClintHighStoreSourceRoute`
classifies a high CLINT word after a served low RAM word. The source
premises determine retirement or a store-access trap at the upper
virtual address. Both results preserve the low RAM write, with the
instruction-cache coherence condition from the low write carried by the
admission predicate. The two accepted CLINT words case has a separate
source admission that derives retirement and the post-write timer
state. Rocq checked both routes in the mixed replay and the register
replay with actual ticks from reset.

The mixed replay also admits an observed aligned bare compressed
64-bit FP store rejected by the SIG version register when PMP allows
the access. The proof matches the exact store-access trap and the
rejected bus transaction. `ScalarAccessW8StoreFaultFirstFragmentActual`
inverts the actual bus trace of a split W8 store fault. When the low word
succeeds, the inversion returns its translation, successful write,
buffer drain, and the remaining high-fragment transactions.

`ScalarAccessBoardExactPmaSourceRvcFpBareSigStoreFaultSchedule` derives
the aligned bare compressed FP store trap at the SIG version register
from a served source fetch and the source address. When PMP allows the
write, the trace records the rejected W8 bus transaction. When PMP
denies the write, the trace contains no data bus transaction. The
observed matcher reuses the source step.

`ScalarAccessBoardExactPmaRvcClintLowStoreSourceRoute` derives the high
walk and matches every high-word route after an accepted low CLINT
word. The cases include a high fault and successful SIG, CLINT, or RAM
writes. The accepted high RAM case uses the stated instruction-cache
coherence condition and drains the write before the actual tick.

`ScalarAccessBoardExactPmaSourceRvcFpRamLowHighStoreProtectionFaultSchedule`
derives the high store-access trap after a committed low RAM word when
the high word hits a PMA denial or a RAM PMP denial. In both cases the
trap reports the high virtual word address and the trace preserves
the low RAM write. Rocq checked all three source additions through
mixed replay and register replay with actual ticks from reset.

For a translated compressed W8 FP store split across two pages, the
source replay derives first-fragment translation faults, PMA denials, and
RAM PMP denials for every split length. The first translated CLINT
fragment also covers PMP denial, native-register rejection, and an
aligned nonstandard write length. These cases trap before the upper
translation and commit no data write. A CLINT native-register rejection
records the failed bus transaction. The high-fragment PMA and RAM PMP
proof likewise supports every two-page split and preserves the committed
low RAM bytes.

The source matcher in
`ScalarAccessBoardExactPmaSourceRvcFpRamLowHighTranslationFaultSchedule`
derives the high translation trap for every two-page split after a
successful low RAM write. It uses the two source walks and the served
compressed fetch to construct actual Sail execution. The fault address is
the upper fragment's virtual start, and the trace includes the committed
low write before the upper walk. Rocq checked all of these first- and
second-fragment fault matchers in the mixed replay and the register
replay with actual ticks from reset.

`ScalarAccessBoardExactPmaSourceRvcFpRamLowHighClintProtectionFaultSchedule`
derives the high CLINT store-access trap after a committed low RAM
write for every two-page split. It distinguishes aligned nonstandard
width rejection from PMP denial and computes the virtual fault address
from the denied physical chunk. The trap preserves the low RAM bytes
and issues no CLINT write transaction. Rocq checked the source matcher,
mixed replay, and register replay with actual ticks from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSplitLoadHighTranslationFaultSchedule`
derives the high translation trap of a compressed W8 FP load from a
served source fetch and two served walks. The low fragment reads RAM,
the trap reports the virtual start of the high fragment, and RAM stays
unchanged. The source matcher derives the Sail observation during the
proof. Rocq checked mixed replay and register replay with actual ticks
from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSplitStore` derives the route for
every translated compressed W8 FP store with two page fragments. From
the source fetch and range plan it classifies the first fragment and,
after a committed low RAM write, classifies the second fragment using
the updated RAM. Cache coherence is required for the RAM writes that
commit. The high CLINT native fault records the failed device write.
A high CLINT physical protection fault stops before the data write.
Rocq checked the matcher in mixed replay and register replay with
actual ticks from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSplitLoadHighPhysicalFaultSchedule`
derives the high PMA or RAM PMP fault after a served low RAM read.
The PMA case reports the high virtual start. The PMP case reports the
virtual address of the first denied chunk. Both preserve RAM. Rocq
checked mixed replay and register replay with actual ticks from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSplitLoadLowPhysicalFaultSchedule`
derives the first-fragment PMA or RAM PMP fault before the high walk.
Its matcher, mixed replay, and register replay with actual ticks from
reset are checked. `ScalarAccessBoardExactPmaTranslatedFirstW8LoadRoute`
classifies a served first walk as a translation fault, a PMA fault,
a CLINT range, or a ROM/RAM range with its first PMP denial or approval.

`ScalarAccessBoardExactPmaSourceRvcFpFirstTranslationFaultSchedule`
derives the first translation fault for singleton and split W8 loads
from the served compressed fetch and first walk. The source matcher
derives the trap observation and records no data read.

`ScalarAccessBoardExactPmaSourceRvcFpServedLoadSchedule` replays
successful compressed W8 loads served by RAM or boot ROM. It covers
bare and translated singleton ranges and all RAM/ROM combinations
for translated page splits. It also covers aligned CLINT singleton
reads and word-pair splits with a low RAM/ROM read followed by a
successful CLINT or SIG read. The proof derives the loaded bytes,
the ordered walk and read trace, the device projection, and the final
FP register from the source execution.

`ScalarAccessBoardExactPmaTranslatedHighW8LoadRoute` classifies the
second served translation. In the boot ROM cases it proves the exact
bounds of the second range and distinguishes acceptance from the
first PMP denial.

The first and high W8 load route classifiers distinguish accepted
CLINT ranges from PMP and native-register failures. The high classifier
also distinguishes the accepted W4 SIG version read from other widths
and denied W4 reads. The checked
`ScalarAccessBoardExactPmaTranslatedFirstW8LoadFaultBody` composes the
first-fragment PMA, RAM/ROM PMP, and CLINT fault bodies.
`ScalarAccessBoardExactPmaTranslatedMemoryLowHighW8FaultBody` composes
the high PMA, RAM/ROM PMP, CLINT and SIG faults after a served low
RAM or ROM read. Each body carries routed bus execution, the matching
MMIO projection, and the fault address from the branch it constructs.

The served compressed-load schedule also covers an accepted low
CLINT word followed by a high RAM, boot ROM, SIG version, or CLINT
word. The low CLINT and high data reads appear in source order in
the routed trace. The same schedule participates in mixed replay
and register replay from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSingletonLoadPhysicalFaultSchedule`
covers translated misaligned singleton FLD and FLDSP when the
served translation is followed by PMA rejection or a first denied
RAM PMP chunk. The source walk and physical checks determine the
trap address. Mixed replay and register replay from reset include
this schedule.

`ScalarAccessBoardExactPmaRvcFpRoutedVirtualFaultSource` matches an
actual Sail macro using a per-entry routed virtual-read fault proof.
It derives the trap observation, including the exception code and
fault address, the exact source label, the MMIO projection, and
the boundary after the clock tick. Its access-fault wrapper consumes
the canonical translated-read body.

`ScalarAccessBoardExactPmaSourceRvcFpSplitLoadAccessFaultSchedule`
uses this wrapper for the first-fragment access fault and the
second-fragment access fault after a served low RAM or ROM read.
The actual compressed fetch and two-fragment source plan suffice
with the selected walk and physical checks. The proof carries both
source walks when the second fragment faults and preserves RAM.
The mixed source-labelled replay and its FP-memory register replay
from reset both check with this schedule included.

`ScalarAccessBoardExactPmaSourceRvcFpTranslatedAlignedSigLoadFaultSchedule`
derives aligned translated FLD and FLDSP faults throughout the SIG
aperture. W8 cannot access a SIG register. A PMP denial records only
the translation walk, while a permitted access records the rejected
SIG transaction after the walk.
`ScalarAccessBoardExactPmaSourceRvcFpBareAlignedDeviceLoadFaultSchedule`
handles bare aligned CLINT and SIG native-register rejections after
PMP permits the access. Both derive the trap from the source fetch
and access, with no supplied Sail trap observation, and are checked
in mixed replay and FP-memory register replay from reset.

`ScalarAccessBoardExactPmaSourceRvcFpSplitLoad` now dispatches a
translated page-crossing FLD or FLDSP from the actual compressed
source fetch and its two-range plan. It derives the two walk results
and routes every successful read or first failing range to a checked
source step. The high-translation-fault schedules keep the completed
low RAM/ROM or CLINT read. The high-access-fault schedule after a low
CLINT read records the successful low MMIO transaction and also the
failed high CLINT transaction when the native register rejects it.
The split load matcher and the aligned translated CLINT protection
and native rejection matcher are included in checked mixed replay
and FP-memory register replay from reset.

The bare and translated misaligned SIG load fault schedules derive
the fault from the compressed fetch, the SIG range, and PMP checks.
They distinguish failure of the first physical chunk from the
platform register's successful W4 read followed by a fault at the
next W4. The replay keeps the successful MMIO read even when PMP
denies the second chunk. Both schedules check in mixed replay and
FP-memory register replay from reset.

`ScalarAccessBoardExactPmaSourceRvcFpAlignedLoad` now proves the
source step and matcher for aligned FLD and FLDSP. The matcher
derives the translation against the current RAM and covers
translation faults, PMA and PMP denials, native device rejections,
and successful RAM, ROM, and CLINT reads. The outer file checks
directly with Rocq.

`ScalarAccessBoardExactPmaSourceRvcFpSingletonTranslationStoreFaultSchedule`
now proves the source step and matcher for a C.FSD or C.FSDSP
translation fault on a single virtual fragment of full width. It
covers both aligned and misaligned virtual addresses and retains
the original memory and translation cache. The store schedule
checks directly with Rocq.

The aligned compressed-load and singleton translation-store-fault
matchers both check in mixed replay and FP-memory register replay
from reset.

`ScalarAccessBoardExactPmaRvcFpSingleRamStoreSchedule` now matches
C.FSD and C.FSDSP when the sole virtual fragment translates to a
permitted RAM range. It covers bare and paged translation, including
misaligned stores that stay in one virtual fragment. The execution
callback accounts for the complete store-buffer drain. The schedule
requires the write to preserve fetch-cache coherence and checks in
mixed source-labelled replay and FP-memory register replay from reset.

The aligned and misaligned singleton compressed-store protection
schedules now cover PMA denial and RAM PMP denial. The aligned CLINT
store-fault schedule distinguishes PMP denial from a rejected device
write and retains the rejected transaction in the latter case. The bare
misaligned CLINT load schedule preserves the low W4 read when the high
W4 faults. These schedules check in mixed replay and FP-memory register
replay from reset.

The translated singleton CLINT store-fault schedule now covers
misaligned C.FSD and C.FSDSP throughout the CLINT aperture. A denied
PMP announcement emits no device transaction. A native rejection
records the attempted write. If the low timer W4 write commits before
the high W4 rejects, the schedule preserves the updated timer state
and both transactions in order. The body, source matcher, mixed replay,
and FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRvcFpMemoryDisabled` derives the
illegal-instruction trap for C.FLD, C.FLDSP, C.FSD, and C.FSDSP when
FS disables floating-point execution. The compressed source fetch
and decode determine the trap without a supplied Sail observation.
The source matcher, mixed replay, and FP-memory register replay from
reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRvcFpWrittenDevicesStoreFault` factors
source replay for compressed stores that commit a device write before
trapping. It carries the post-write CLINT and SIG register relations
through trap handling and clocking, along with the exact routed
transaction list. Its trap finalizer, macro wrapper, and source
adapter check with Rocq and are registered in the proof project.

The total compressed FP load matcher in
`ScalarAccessBoardExactPmaSourceRvcFpLoad` dispatches C.FLD and C.FLDSP
with floating point enabled across aligned, misaligned singleton, and
page-split virtual ranges. The translated misaligned CLINT singleton
branch retains the exact translation and device transaction order,
the post-walk TLB, and the fault address. The singleton proof, total
load matcher, mixed replay, and FP-memory register replay from reset
all check with Rocq.

The aligned compressed SIG store-fault schedule matches an allowed
PMP check followed by a rejected native device write, in both bare
and paged modes. Its source matcher checks in mixed replay and
FP-memory register replay from reset. The shared platform SIG
split-store theorem in
`ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStoreFromWalk`
checks both translation modes and preserves the SIG register updates
when the low write commits before the high write faults.

`ScalarAccessBoardExactPmaSourceRawFpMemoryDisabled` derives the
illegal-instruction trap for 32-bit FLW, FLD, FSW, and FSD with FS off
from the source fetch and opcode fields. The source matcher, mixed
replay, and FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpServedLoadSchedule` matches
enabled FLW and FLD when the access is served by RAM, ROM, or an
aligned CLINT register. It also covers FLW from the SIG version and
platform registers in bare and paged modes, and translated split
loads with each segment served by RAM or ROM. The source schedule,
mixed replay, and FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRvcFpAlignedClintStoreSuccessSchedule`
matches successful C.FSD and C.FSDSP writes to the aligned CLINT timer
and interrupt registers. The proof carries the new CLINT state through
clocking and preserves cache coherence because the write leaves RAM
unchanged. The source matcher, mixed replay, and FP-memory register
replay from reset all check with Rocq.

The bare misaligned CLINT singleton store-fault schedule now matches
C.FSD and C.FSDSP throughout the CLINT aperture. It distinguishes
PMP announcement denial, rejected native writes, and the low timer
W4 write that commits before the high W4 rejects. The latter case
keeps the updated timer state and both ordered transactions through
trap handling and clocking. The body, source matcher, mixed replay,
and FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpAlignedClintStoreSchedule`
matches aligned FSW and FSD that pass PMP and reach a native CLINT
register after a bare or paged data translation. The source matcher
derives retirement and preserves the exact CLINT state and write
transaction. The matcher, mixed replay, and FP-memory register replay
from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreSchedule` matches
aligned FSW writes to SIG in bare and paged modes. The platform-register
case preserves the updated SIG state, and the version-register case
matches the accepted write with unchanged SIG state. Both record the
exact write transaction. The source matcher, mixed replay, and FP-memory
register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpLoadFirstTranslationTrap` matches
enabled FLW and FLD when the first data translation faults. The proof
derives the single-page or split-page geometry from the source address
and width, then derives the Sail trap observation from active execution.
The matcher records the exact fetch and walk trace and checks in mixed
replay and FP-memory register replay from reset.

`ScalarAccessBoardExactPmaSourceRawFpStoreFirstTranslationTrap` matches
enabled FSW and FSD when the first data translation faults. The proof
derives single-page or split-page geometry from the source address and
width, then uses the generated floating-point store execution to derive
the Sail trap and match the exact fetch and walk trace. The source
matcher, mixed replay, and FP-memory register replay from reset all
check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpSplitLoadHighTranslationFaultSchedule`
matches enabled FLW and FLD when the low fragment reads RAM and the high
fragment faults in translation. The proof derives the Sail split from
the source geometry and retains the low read, the translation cache
update, and the faulting virtual address through the trap. The source
matcher, mixed replay, and FP-memory register replay from reset all
check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpRamLowHighTranslationFaultSchedule`
matches enabled FSW and FSD when the low fragment commits bytes to RAM
and the high translation faults. The proof carries the exact low writes
and both walk traces, the new RAM and translation cache, and the faulting
virtual address through trap handling. Cache coherence is required for
the resulting RAM contents. The source matcher, mixed replay, and
FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreFaultSchedule`
matches enabled FSD whose aligned W8 write is rejected by SIG after
passing PMP, in bare and paged modes. It records the rejected transaction
and preserves RAM and the device registers. The source matcher, mixed
replay, and FP-memory register replay from reset all check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpSingleRamStoreSchedule` matches
enabled FSW and FSD whose single virtual fragment writes to RAM, in
bare or paged mode. The shared callback derives the generated store
execution for either width and the exact buffer drain. The source
matcher carries the translation cache and the written bytes to
retirement, with cache coherence required for the resulting RAM.
The matcher, mixed replay, and FP-memory register replay from reset all
check with Rocq.

`ScalarAccessBoardExactPmaSourceRawFpRamRamStoreSchedule` matches
enabled FSW and FSD that write two RAM fragments across a page
boundary. The high translation walk reads the RAM produced by the
low write. The source matcher preserves the ordered walk and drain
transactions, both fragments' bytes, and the final translation
cache. It requires cache coherence for the resulting RAM.

The raw FP singleton misaligned and split low/high physical load
fault schedules match FLW and FLD after successful translation.
They distinguish PMA rejection and RAM PMP denial, retain the exact
walks and any successful reads, and carry the faulting virtual
address and updated translation cache through trap handling. These
three schedules and the two-fragment RAM store schedule check in mixed
replay and FP-memory register replay from reset.

The raw FSW/FSD store protection matchers cover aligned and singleton
misaligned accesses and either fragment of a split access. They match
PMA rejection and PMP denial. When the high fragment faults after a
low RAM write, the high walk uses the resulting RAM, and the proof
carries that RAM and the ordered low writes through trap handling.
All four source matchers, mixed replay, and FP-memory register replay
from reset check with Rocq.

The compressed singleton store dispatcher has three remaining
misaligned SIG branches. The physical PMP denial proof in
`ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpPhysical.v`
checks native W1, W2, and W4 subaccesses and uses the first denied
chunk. The virtual wrapper must preserve that chunk's address in
both Bare and paged modes. When PMP allows every chunk, either the
first native SIG write is rejected, or a W4 platform write can
update SIG before the high W4 rejects. The latter's source and
walk proofs rechecked against the current geometry module. The
compressed instruction execution and macro wrappers for those
paths are in progress. The combined dispatcher must only be
promoted after all three branches check.

The aligned raw FP load protection matchers cover FLW and FLD in Bare
mode (PMP and PMA), and in paged mode after successful translation
(RAM PMP denial and PMA denial). The paged cases reconstruct the data
walk and its translation-cache update. All three source matchers,
mixed replay, and FP-memory register replay from reset check with Rocq.
The compressed store wrapper for faults that leave device state
unchanged also checks with Rocq.

The compressed SIG platform store branch now checks through C.FSD
and C.FSDSP execution and trap finalization. It handles both a
rejected low W4 and an accepted low W4 followed by rejection of the
high W4. In the latter case the source and Sail endpoints retain the
SIG update and report the high fragment's virtual address.

Six additional raw FP load source matchers now check in mixed replay
and FP-memory register replay from reset. They cover aligned Bare
device rejection by CLINT or SIG, aligned paged rejection by CLINT
or SIG, and aligned paged PMP denial in the SIG aperture. Misaligned
Bare FLD in CLINT or SIG uses the native chunks to determine the
reported address. The paged FLD SIG platform split preserves the
successful low W4 read before the rejected high W4 and reports the
high fragment's virtual address.

Three more raw FP matchers check in mixed replay and FP-memory register
replay from reset. They cover first-chunk faults in translated misaligned
SIG loads, translated misaligned CLINT FLD device faults, and aligned
CLINT FSW/FSD PMP denial or register rejection in Bare and paged modes.

The misaligned W8 SIG native rejection and first PMP denial now have
checked from-walk theorems with real Sail virtual write execution, in
Bare and paged modes. The PMP denial keeps the walk trace and uses the
first denied chunk's fault address. The native rejection keeps the walk
and the rejected physical write. The compressed singleton and total
C.FSD/C.FSDSP store dispatchers compile using these theorems and the
existing split-store matcher. The source admission keeps the instruction
cache coherence premise for successful RAM writes.

ScalarAccessBoardExactPmaSourceRvcFpMemory now dispatches compressed
FLD/FSD and their stack-pointer forms, including the FS-disabled trap.
It is admitted in the source-labelled mixed replay. The combined
matcher, mixed replay, and FP-memory register replay from reset all
compile. Its input keeps the successful-store cache coherence premise
from the store dispatcher.

Raw FSD source replay now covers Bare and translated misaligned SIG
stores, a committed low RAM fragment followed by a high SIG or CLINT
fault, and translated aligned SIG rejection for both FSW and FSD.
The split-store matchers preserve the low RAM commit. These source
admissions check in mixed replay and FP-memory register replay from reset.

Raw FLW/FLD source replay now matches PMP denial or native CLINT
rejection on the first range of a two-page load. Raw FLD also matches
a successful low ROM read followed by a high CLINT fault, or a low
CLINT read followed by a high PMP or PMA fault. These proofs preserve
the successful low read and both walks where applicable. Mixed
replay and FP-memory register replay from reset check with Rocq.

Raw FLD source replay also matches a successful low CLINT W4 read
followed by a failed high translation. The callback keeps the accepted
device read and both page-walk traces, and the trap uses the second
range's virtual address and the actual translation exception. Mixed
replay and FP-memory register replay from reset check in Rocq.

Raw FLD source replay now also covers a translated misaligned singleton
load denied by ROM PMP. The matcher retains its translation and physical
read prefix and uses the address of the denied physical subaccess to
compute the reported virtual fault address. Mixed replay and FP-memory
register replay from reset check in Rocq.

Raw FLD source replay now also covers a low RAM W4 read followed by a
high translated CLINT load fault. Raw FSD source replay covers a committed
low CLINT W4 store followed by a high translation fault, with exact
walks and the updated device state retained across the trap and tick.
Both source admissions check in mixed replay and FP-memory register
replay from reset.

Raw FSD replay now preserves an accepted low CLINT W4 store when the
high range fails PMA, RAM PMP, or CLINT PMP/native write checks.
The native CLINT rejection retains its faulting bus transaction.
Mixed replay and FP-memory register replay from reset check in Rocq.

Raw FSD replay now covers native CLINT rejection on misaligned Bare and
translated singleton accesses. The translated case retains the page walk
and the native write prefix before the fault. Mixed replay and FP-memory
register replay from reset check in Rocq.

Raw FSD replay now covers translated split stores that retire after
CLINT/CLINT, CLINT/SIG, RAM/CLINT, and CLINT/RAM accesses. The matchers
retain both walks and the ordered writes, including the updated memory
used by the high walk after a low RAM write and the post-retirement
RAM buffer drain after a low CLINT write. Raw FLD also covers two
successful translated CLINT word reads. These admissions check in
mixed replay and FP-memory register replay from reset.

Raw FSD replay now also covers a successful low RAM W4 write and high
SIG W4 write, with the second walk reading RAM after the low commit.
Raw FLD covers a successful low RAM or ROM W4 read followed by a high
SIG version read, and a successful low CLINT W4 read followed by a high
RAM W4 read. Mixed replay and FP-memory register replay from reset check
these admissions in Rocq.

Raw FLW and FLD now have a source-driven dispatch for every aligned
load covered by the exact board. It classifies PMA and PMP before
selecting the RAM, ROM, CLINT or SIG route, handles Bare and translated
addresses, and reuses the first-translation trap proof when the walk
fails. The aligned translated PMP matcher covers any admitted PMA
attributes, including ROM. Raw FSD also matches an accepted SIG
platform word write followed by rejection of the next native word
within the same misaligned access. These admissions check in mixed
replay and FP-memory register replay from reset.

Raw FLW and FLD now match Bare misaligned physical load faults when
PMA rejects the range or PMP denies a fragment in RAM or ROM. The PMP
cases retain any reads before the first denied fragment and use its
virtual fault address. The matcher checks in mixed replay and
FP-memory register replay from reset. The width-generic singleton load
classifier is checked and listed in the proof project.

### Raw singleton misaligned loads and split memory reads with high translation fault

`ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedLoad.v` dispatches both
FLW and FLD whenever the source plan is one misaligned virtual range. It
classifies the Bare or translated physical range and selects RAM/ROM success,
PMA or PMP rejection, or the exact SIG/CLINT rejection path. The W4 CLINT
callbacks and source schedules cover both Bare and translated cases, with the
translated variant preserving the page-walk transactions. The width-generalized
SIG and ROM callbacks retain any accepted prefix and the exact virtual fault
address. The five W4 CLINT modules arrived in subagent commit `de415b3`.

`ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadTranslationFaultSchedule.v`
handles FLW/FLD with an accepted low RAM or ROM read followed by failure during
the high translation. The source matcher retains both page-walk traces and
the accepted low reads in order, and reports the high fragment's virtual
address. The final TLB reflects the successful low translation.

Both dispatchers are in the proof project list and mixed source-labelled
matcher. Rocq checked the individual modules, mixed observed replay, and the
register replay from reset. The build logs are
`/tmp/opencode/{mixed,reset}-raw-fp-load-singleton-memory-translation.log`.

#### 2026-12-12 continuation: translated raw FP split loads

`ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadAccessFaultSchedule.v`
handles FLW and FLD with an accepted low RAM or ROM read followed by a high
PMA, PMP, CLINT, or SIG access fault. It preserves the low read, the two
page-walk traces, and the precise virtual fault address. The mixed replay and
register replay from reset both checked in
`/tmp/opencode/{mixed,reset}-raw-fp-load-memory-high-access.log`.

The low-CLINT branches for a high protection or native CLINT fault, a
successful high boot-ROM read, and a successful high SIG version read all
checked individually. Their source matchers are in the proof project list
and mixed replay. The combined check surfaced a compiled dependency mismatch
after extending `TranslatedFirstW8LoadFaultBody`. The width-generic theorem
is being moved to its own module so the old dependency can be restored.
The width-generic first and high fragment route classifiers have also checked.

#### 2026-12-12 continuation: total raw FLW and FLD source dispatch

`ScalarAccessBoardExactPmaSourceRawFpSplitLoad.v` covers translated
two-range FLW/FLD operations from the actual base instruction fetched from
RAM. It dispatches the first walk and physical checks, then routes the high
fragment after any accepted low RAM, ROM, or CLINT read. The branches
preserve the ordered page walks and physical transactions, precise trap
addresses, and resulting translation cache.

`ScalarAccessBoardExactPmaSourceRawFpLoad.v` combines FS-disabled,
aligned, singleton misaligned, and two-range load dispatch. Both
matchers and the width-generic first-fragment provider are in
`_CoqProject.proofs`. Mixed observed replay and FP-memory register replay
from reset checked in `/tmp/opencode/{mixed,reset}-raw-fp-load-total.log`.
Rebuilding the affected compressed-load modules resolved the previously
reported dependency mismatch.

#### 2026-12-12 continuation: raw FP split-store fault branches

The width-generic first-fragment store classifier checked. The raw source
matchers for a first-fragment CLINT fault, a committed low RAM write followed
by a high CLINT access fault, and a committed low CLINT write followed by
high SIG PMP denial checked and are integrated. The high CLINT callbacks
handle both FSW and FSD and preserve the high walk against RAM after the low
write. Mixed observed replay and FP register replay from reset checked in
`/tmp/opencode/{mixed,reset}-raw-fp-split-store-leaves.log`.

#### 2026-12-12 continuation: raw FSD after an accepted low CLINT write

`ScalarAccessBoardExactPmaSourceRawFpClintLowStore.v` dispatches the high
fragment after a successful low CLINT word write. It handles translation,
PMA, PMP, native CLINT faults, and successful writes to high RAM, CLINT,
or SIG. It retains the low device effect and accounts for cache coherence
when the high write reaches RAM. Mixed observed replay and FP register
replay from reset checked in
`/tmp/opencode/{mixed,reset}-raw-fp-clint-low-total.log`.

#### 2026-12-12 continuation: raw FSW singleton faults and split SIG faults

The source matchers for misaligned FSW to SIG and to CLINT in Bare and
translated modes checked. The width-generic high SIG access-fault matcher
covers FSW and FSD after a committed low RAM fragment. It preserves the
low RAM update, both walks, the final translation cache, and the rejecting
native transaction when the access reaches SIG. These matchers and their
providers are in `_CoqProject.proofs`. Mixed observed replay and FP register
replay from reset checked in `/tmp/opencode/{mixed,reset}-raw-fp-sig-high-w4.log`.

#### 2026-12-12 continuation: raw FSW and FSD misaligned singleton dispatch

`ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedStore.v` now
dispatches all writable destinations and fault outcomes for a misaligned
FSW or FSD confined to a single virtual range. The reserved SIG platform
payload is handled by a separate source matcher, with the original
privileged state and the rejecting W4 transaction. Both source matchers
are in `_CoqProject.proofs`. Mixed observed replay and FP register replay
from reset checked in `/tmp/opencode/{mixed,reset}-raw-fp-singleton-store.log`.

#### 2026-12-12 continuation: raw FSW and FSD aligned dispatch

`ScalarAccessBoardExactPmaSourceRawFpAlignedStore.v` dispatches both raw
widths from the actual aligned fetch. The FSW SIG rejection matcher
distinguishes native address rejection from a reserved platform payload
in Bare and translated modes. The full aligned dispatcher and its
providers are in `_CoqProject.proofs`. Mixed observed replay and FP
register replay from reset checked in
`/tmp/opencode/{mixed,reset}-raw-fp-aligned-store.log`.

The split-store continuation after a committed low RAM fragment has
checked geometry and the high RAM, PMA rejection, and translation-fault
branches in isolation. Its final SIG and CLINT branches are in progress.

#### 2026-12-12 continuation: raw integer STORE after committing the low RAM fragment

The three source matchers for high translation failure, RAM PMP denial,
and PMA rejection start from the actual fetched STORE word. They retain
the low RAM write, check the high walk against that updated RAM, and
preserve the precise trap address and resulting translation cache. All
three are in `_CoqProject.proofs`. Mixed observed replay and FP register
replay from reset checked in `/tmp/opencode/{mixed,reset}-raw-integer-high-faults.log`.

#### 2026-12-12 continuation: raw integer STORE first-range faults

`ScalarAccessBoardExactPmaSourceRawIntegerFirstStoreFaultSchedule.v`
handles translation failure and PMA or PMP rejection of the first virtual
range, whether the actual fetched STORE is aligned, confined to one
misaligned range, or split at a translated page boundary. It retains the
fault-specific virtual address, fetched I-cache and translation cache,
unchanged RAM, and the machine PMM frame. The matcher is in
`_CoqProject.proofs`. Mixed observed replay and FP register replay from
reset checked in `/tmp/opencode/{mixed,reset}-raw-integer-first-store.log`.

#### 2026-12-12 continuation: aligned raw integer STORE to RAM

`ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreSchedule.v`
starts from the fetched SB, SH, SW, or SD word. It preserves the
committed bytes, translated instruction and data state, and machine
PMM controls. The cache premise requires fetched I-cache bytes to lie
outside the store footprint. The standalone proof checked in
`/tmp/opencode/root-integer-aligned-ram-store2.log` and is in
`_CoqProject.proofs`.

#### 2026-12-12 continuation: raw floating-point memory dispatch

`ScalarAccessBoardExactPmaSourceRawFpRamLowSplitStore.v` certifies the
continuation after the low RAM fragment commits, including high
translation failure, RAM/PMA rejection, and SIG or CLINT success and
rejection. The second page walk reads the updated RAM. The combined
`ScalarAccessBoardExactPmaSourceRawFpMemory.v` matcher dispatches FLW,
FLD, FSW, and FSD from the actual sampled fetch, including FS-disabled
traps. Replay uses a one-tick schedule, a RAM fetch trace, an exact
board boundary with machine PMM disabled, and I-cache coherence across
committed RAM writes. The split, store, and memory matchers are in
`_CoqProject.proofs`. Single-file checks passed in
`/tmp/opencode/root-raw-fp-{RamLowSplitStore,SplitStore,Store,Memory}.log`.
Mixed observed replay and FP register replay from reset both checked in
`/tmp/opencode/{mixed,reset}-raw-fp-memory-total.log`.

The same mixed and reset checks include the raw integer aligned RAM,
two-fragment RAM/RAM, and SD RAM/SIG success matchers. The newly
integrated split SD RAM/CLINT success matcher passed its standalone and
combined replay checks. The combined checks additionally cover actual
misaligned STORE in one RAM fragment and two RAM fragments from the
source fetch and translations, in `/tmp/opencode/{mixed,reset}-raw-int-ram-store-success.log`.

The raw integer store dispatcher selects aligned and misaligned replay from
the fetched SB, SH, SW, or SD instruction and its effective address. The
route premises cover first-fragment translation and protection faults, RAM
success in aligned, singleton, and split cases, and high-fragment faults
after a low RAM write. The high-fragment CLINT fault matcher checks that
the second walk sees the updated RAM and distinguishes protection denial
from an issued CLINT write that returns `BusFault`. The admitted device
routes also include split SD success to SIG or CLINT and aligned translated
SW success to the SIG version register or an accepted platform payload.
Aligned raw integer loads from RAM now use the actual fetched LOAD, the
source translation, and the register writeback and retirement proofs.
The updated dispatcher and leaves passed mixed replay and FP register
replay from reset in `/tmp/opencode/{mixed,reset}-raw-int-dispatch.log`.

The raw integer LOAD dispatcher decodes the actual fetched opcode and
funct3. Its aligned routes admit RAM and translated CLINT reads, ordinary
protection faults, translation faults, and translated CLINT device faults.
Its misaligned routes admit singleton and two-fragment RAM reads and
first-fragment translation faults. The latter handles singleton and split
geometry and preserves the successful fetch's instruction-cache state.
The dispatcher and individual matchers passed mixed observed replay and FP
register replay from reset in `/tmp/opencode/int-load-fault-*.log`.

Raw integer LOAD dispatch now proves paged first-fragment PMA and PMP
faults and second-fragment translation, PMA, and PMP faults after a
successful low RAM read. Bare misaligned PMP denial preserves the exact
RAM prefix and fault address. The CLINT additions cover rejection in the
first split range and a second translation fault after an accepted CLINT
word read. Aligned raw integer STORE dispatch adds translated SW SIG
success and device rejection and native CLINT success. These source
schedules and the dispatchers passed mixed observed replay and FP register
replay from reset in `/tmp/opencode/{mixed,reset}-int-device.log`.

The unified raw integer memory entry dispatches the fetched LOAD or STORE
opcode through the integer route predicates. The LOAD dispatcher now admits
aligned translated SIG version/platform reads and SIG rejection, aligned
Bare SIG reads, second-range faults after a CLINT read, accepted CLINT-first
pairs, and RAM-first pairs with an accepted or rejected CLINT second range.
The STORE dispatcher admits aligned native CLINT rejection and generic
RAM-low/SIG-high access faults. The mixed replay and FP register replay from
reset passed in `/tmp/opencode/{mixed,reset}-int-device-extend.log`.
The unified entry still requires the integer board route predicates.

Raw integer LOAD dispatch now includes Bare aligned SIG device rejection,
Bare aligned CLINT success and rejection, RAM-low/SIG-high rejection, and
RAM- or ROM-low/SIG-high LD success. New STORE replay cases retain the
committed low CLINT write across high translation, protection, and CLINT
access faults, and cover a second accepted CLINT word write. These branches
passed mixed replay and FP register replay from reset in
`/tmp/opencode/{mixed,reset}-int-bare-low-clint.log`.

Raw integer LOAD dispatch now also covers a singleton boot ROM read in
Bare or translated mode, including aligned and misaligned virtual
addresses and all legal integer LOAD encodings. The input supplies the
actual translation and a permitted ROM read range. The result preserves
the exact load bytes, register writeback and retirement. The combined
memory matcher, mixed observed replay and FP register replay from reset
checked in `/tmp/opencode/int-rom-{Memory,MixedObservedReplay,RegisterReplayFpMemory}.log`.

Raw integer LOAD dispatch now handles two successful translated memory
ranges with either RAM or boot ROM on each side. After a successful RAM
or ROM low read, the high range can also report SIG rejection at any
legal integer LOAD width. The mixed replay records the low read and both
walks before the high fault. The combined memory matcher, mixed observed
replay and FP register replay from reset checked in
`/tmp/opencode/int-rom-pair-{Memory,MixedObservedReplay,RegisterReplayFpMemory}.log`.

The raw integer LOAD dispatcher now admits high CLINT rejection after an
accepted RAM or ROM low read at any legal width. The high phase preserves
the walk and precisely the native bus request that Sail issues. It also
admits a successful LD with a four-byte ROM prefix and an accepted CLINT
word suffix. The combined memory matcher, mixed observed replay and FP
register replay from reset checked in `/tmp/opencode/int-rom-clint-*.log`.

Raw integer split LOAD now preserves a successful RAM or boot ROM low
read across a high translation fault, a high PMA rejection, or a high
RAM or boot ROM PMP rejection, at every legal integer LOAD width.
Translation faults retain the low translation's TLB and report the second
virtual range's start. PMP rejection retains the permitted high byte
prefix and reports the first denied byte's virtual address. The LOAD and
memory dispatchers, mixed replay, and FP register replay from reset all
checked in `/tmp/opencode/int-memory-high-fault-*.log`.

Raw integer SD now selects the high fragment after a successful low CLINT
word write. The source preserves the low timer side effect on translation,
PMA, PMP and device faults, and completes successful high RAM, CLINT and
SIG writes. Translated misaligned singleton W4 STORE also covers exact
CLINT rejection. The STORE dispatchers and combined replay checked in
`/tmp/opencode/int-total-clint-*.log` and
`/tmp/opencode/int-device-rom-*.log`.

The integer LOAD dispatcher now admits boot ROM PMP denial for translated
singleton and split first ranges and Bare misaligned accesses. It keeps
the permitted byte prefix and reports the first denied virtual byte.
Bare and translated misaligned SIG LOAD also use the actual native
transaction sequence, including the first accepted word of the W8 SIG
platform case. The combined LOAD dispatcher, memory matcher and mixed
replay checked in `/tmp/opencode/int-rom-sig-*.log`.

All aligned integer LOAD routes now follow from source translation and
physical checks. Bare W1 and W2 loads inside the CLINT window replay the
native rejected request even though the virtual address is aligned.
The aligned dispatch and the standalone leaf checked in
`/tmp/opencode/int-route-third-SourceRawIntegerAlignedLoadDispatch.log`
and `/tmp/opencode/int-aligned-BareAlignedNarrowClintLoadDeviceFaultSchedule.log`.
The high-fragment classifier now handles every integer LOAD width.
A successful first CLINT word read has a separate source schedule for
high PMA or PMP rejection. These checked in
`/tmp/opencode/int-route-high-final.log` and
`/tmp/opencode/int-route-SourceRawIntegerClintLowHighLoadProtectionFaultSchedule.log`.

The split integer LOAD route now follows from the actual first and
second translations, device decode, and protection checks. No split
route admission is needed by the total route lemma. The combined
misaligned classifier needs a callback only for singleton CLINT after
successful translation and protection checks. This classifier, raw
integer memory dispatch, mixed replay, and FP register replay from
reset checked in `/tmp/opencode/int-split-checked-*.log`. The same
mixed and reset checks include the all-width translated aligned SIG
STORE decoder-rejection schedule.

Translated misaligned singleton W8 CLINT LOAD now replays the
device fault at the first failing byte. The singleton CLINT admission
excludes this route. The aligned integer STORE dispatcher now classifies
PMA/PMP and CLINT itself. It dispatches alignment-preserving translated
SIG writes using the actual platform-word decoder, and Bare SIG
decoder rejection at every integer width. Its remaining admission
covers RAM instruction-cache disjointness and Bare SIG writes at
native register widths. STORE dispatch, integer memory dispatch, mixed
replay and FP register replay from reset checked in
`/tmp/opencode/int-aligned-store-admission-v2-*.log`.

Bare aligned W4 SIG platform writes rejected by the word decoder
now enter the native store fault schedule. Misaligned W4 SIG stores
and misaligned W8 SIG stores with an initial PMP or native decoder
rejection now enter the integer STORE dispatcher in both translation
modes. Aligned and misaligned STORE dispatchers, integer memory
dispatch, mixed replay, and FP register replay from reset checked in
`/tmp/opencode/int-sig-w4-w8-*.log`.

Misaligned W8 SIG STORE now dispatches a first PMP rejection, a native
decoder rejection, or a W4 platform write at the first physical chunk.
An accepted platform word commits SIG state before the high-word access
fault. A reserved platform word faults before changing SIG. Both platform
schedules and the integer routed device-fault wrapper checked in
`/tmp/opencode/int-sig-platform-{Fault,ReservedFault}.log` and
`/tmp/opencode/int-written-devices.log`. The two STORE dispatchers checked
in `/tmp/opencode/int-sig-platform-{store-dispatch,StoreDispatch}.log`.

The Bare misaligned singleton CLINT LOAD schedule and the translated W2
and W4 schedules also checked as individual leaves. Integration into
the total integer LOAD classifier and downstream replay is in progress.

Misaligned W2 SIG STORE now replays both PMP denial and native decoder
rejection under Bare or paged translation. The leaf and both integer
STORE dispatchers checked in `/tmp/opencode/int-sig-w2-*.log`.
The Bare misaligned singleton CLINT STORE leaf now covers every width
that can be misaligned, including the W8 low timer-word update followed
by a high-word fault. The translated narrow singleton CLINT STORE
schedule accepts W2 and W4. These leaves checked in
`/tmp/opencode/int-clint-BareMisalignedClintStoreFaultSchedule.log` and
`/tmp/opencode/int-narrow-clint-*.log`.

The translated W8 singleton CLINT STORE schedule and both integer STORE
dispatchers checked in `/tmp/opencode/int-clint-*.log`. The W8 schedule
preserves the first timer-word update when the high word faults. The
raw integer LOAD dispatcher now constructs its own routes, including
the Bare and translated singleton CLINT cases, and checked in
`/tmp/opencode/load_dispatch.log`. The first-fragment integer STORE
classifier checked with the pinned Rocq wrapper. The high-fragment
CLINT and SIG fault schedules now accept W2 integer STORE as well as
W4 and W8. Their integer and FP leaves checked in
`/tmp/opencode/int-high-clint-*.log` and
`/tmp/opencode/int-high-sig-*.log`.

The non-aligned integer STORE dispatcher now derives its route from the
first and second translation walks, PMA/PMP checks, and native device
decoders. Its public premise carries cache coherence only for writes
that can change RAM. The first- and high-fragment route proofs checked
in `/tmp/opencode/int-first-store-cache.log` and
`/tmp/opencode/int-high-store-cache.log`. The top-level STORE dispatcher
checked in
`/tmp/opencode/int-cache-chain-ScalarAccessBoardExactPmaSourceRawIntegerStoreDispatch.log`.
Aligned Bare SIG version and platform-word retirement are still needed
to remove the aligned STORE route callback.
The raw integer memory matcher, mixed observed matcher, and FP memory
register replay from reset all rechecked with these integer LOAD and
STORE interfaces in `/tmp/opencode/int-cache-chain-*.log`.

Bare aligned integer SW now retires on a SIG version write or an
accepted platform write. The source schedule uses the exact device
state after the write and matches the observed MMIO transaction. The
aligned STORE dispatcher derives this route from the native decoder,
PMP and the active translation mode. Its RAM branch requires coherence
with the actual post-write memory, allowing an overlapping write that
preserves the cached bytes. Integer LOAD/STORE, mixed observed replay
and register replay with actual ticks from reset checked together in
`/tmp/opencode/int-bare-sig-chain-*.log`. The two SIG operation bodies
and the combined retirement schedule are in the proof roster.

`ScalarAccessBoardExactPmaRawIntegerReservedMemoryDecode.v` checks the
reserved integer LOAD and STORE source decoder rejections. The pinned
Sail LOAD decoder rejects the unsigned eight-byte candidate via
`valid_load_encdec`. For `0x00007003`, Sail computes `ILLEGAL` and the
exact-board illegal-fetch matcher discharges both decode premises.
The generic matcher still takes the Sail decode equality as a premise.
The focused symbolic decoder probe in
`/tmp/opencode/RawIntegerReservedLoadFocusedPrefixProbe.v` timed out
during the LOAD arm simplification. See `int-reserved-7003.log` and
`int-reserved-load-focused.log` under `/tmp/opencode/`.

The singleton non-aligned integer RAM STORE now uses coherence with the
actual post-write memory. Its leaf and misaligned dispatcher checked in
`/tmp/opencode/int-single-post-*.log`. The CLINT-to-RAM split proof now
allows the same post-write evidence for its high RAM fragment, and its
native execution proof and existing compressed adapter both checked in
`/tmp/opencode/int-clint-post-*.log`.

The cross-page integer STORE dispatcher now takes coherence with the
actual post-write RAM for both RAM-to-RAM and CLINT-to-RAM success.
The RAM-to-RAM path still requires coherence after the low fragment
for branches that can fault or finish on a device. The STORE dispatcher,
raw integer memory matcher, mixed observed matcher, and register replay
with actual ticks from reset checked together in
`/tmp/opencode/int-combined-post-*.log`.

The Bare compressed C.SW execution body checked for both SIG version
and accepted platform writes in `/tmp/CompressedBareSigStoreBody.v`.
It reuses the integer execution bodies with the compressed operands and
returns the single expected MMIO transaction. The RVC fetch and decode,
two-byte PC advance, and observed retirement still need to be composed.
The checked body remains in scratch. See
`/tmp/opencode/compressed-bare-sig-store-body.log`.

### Csw-Dec12 — Bare C.SW SIG retirement and reserved STORE

`CompressedBareSigStoreBody.v` and `CompressedBareSigStoreRetire.v` are
in the roster. Given a matched compressed fetch and a Sail macro step,
`scalar_exact_board_compressed_bare_sig_store_reflects` proves source
retirement with PC + 2, the singleton MMIO projection, clocked execution,
and the next exact boundary for SIG version and accepted platform writes.
The proof uses the offset-aware fetch frame and proves the control frame
from register lookups. The next step is to derive the matched fetch from
source execution and connect this theorem to the compressed dispatcher.

`ScalarAccessBoardExactPmaRawIntegerReservedMemoryDecode.v` now also
checks Sail ILLEGAL and the illegal-fetch matcher for 0x4023, 0x5023,
0x6023 and 0x7023. These are concrete representatives only.
Single-file logs are in /tmp/opencode/{csw-body,csw-ret,store-all}.log.

### Audit-Dec12 — Roster checks

Of 4,293 proof sources on disk, 4,221 were listed. Review the 72 others
before deciding which to keep in the build. Two listed files lacked objects
and failed focused checks. The SIG geometry proof now imports the SIG
constants and computes the two closed predicates. The first RVC FP route
matcher now imports SailBridge and omits three unused, untyped arguments
from its input predicate. The matcher still quantifies over the board inputs.
Both files passed single-file checks. No clean full build was run here.
