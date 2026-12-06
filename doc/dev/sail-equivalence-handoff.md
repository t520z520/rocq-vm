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
