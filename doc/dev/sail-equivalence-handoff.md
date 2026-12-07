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
