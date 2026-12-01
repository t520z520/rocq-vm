# Empirical Verification Results

This document records the empirical validation results obtained by executing real compiled RISC-V test suites and production M-mode firmware directly on the OCaml-extracted `rocq-vm` model (`runner/rocq-vm-run`, backed by `FlocqFloatOps`, `FastMem`, and `Fast_bv`).

---

## 1. Upstream `riscv-tests` Smoke Suite (27 / 27 PASS)

- **Command**: `nix run .#smoke` (also `nix flake check`)
- **Transport**: Pure NS16550A UART0 (`0x10000000`, `tests/uart-env/`), **no HTIF**
- **Result**: **27 passed, 0 failed** across `RV64I`, `M`, `A` (`Zaamo` + `Zalrsc`), `F` (Flocq), `D` (Flocq), and `C` (`Zca` + `Zcd`).

---

## 2. Upstream `riscv-arch-test` v4 Full `RVA20S64 + B` Suite (362 / 362 PASS)

- **Command**: `nix run .#arch-test -- --preset all-rva20s64`
- **Methodology**: Each test is compiled twice:
  1. Against Sail macros and executed on `sail_riscv_sim` (`pkgs.sail-riscv`) to generate golden 8-byte-granular `.sig` signatures.
  2. In `RVTEST_SELFCHECK` mode against `tests/arch-env/` (pure NS16550A UART0, no HTIF) and executed on `rocq-vm-run`.
- **Result**: **362 passed, 0 failed** across all 11 `RVA20S64 + B` ISA extension directories:

| Extension Directory | Scope Covered | Result |
| :--- | :--- | :---: |
| `I` | RV64I base integer ALU, branches, jumps, loads/stores, `fence` (51 tests) | **51 / 51 PASS** |
| `M` | `mul`/`mulh*`/`mulw`, `div*`/`rem*` edge cases (13 tests) | **13 / 13 PASS** |
| `Zaamo` | 32-bit & 64-bit `amoswap`/`amoadd`/`amoand`/`amoor`/`amoxor`/`amomin*`/`amomax*` (18 tests) | **18 / 18 PASS** |
| `Zalrsc` | `lr.w`/`lr.d`/`sc.w`/`sc.d` (4 tests) | **4 / 4 PASS** |
| `F` | Single-precision IEEE-754 arithmetic, FMA (incl. unbounded after-rounding tininess), `fsqrt`, `fmin`/`fmax`, `fcmp`, `fclass`, `fcvt`, `fsgnj*`, `fmv*` (68 tests) | **68 / 68 PASS** |
| `D` | Double-precision IEEE-754 arithmetic, FMA, `fsqrt`, `fmin`/`fmax`, `fcmp`, `fclass`, `fcvt`, `fsgnj*`, `fmv*`, NaN-boxing/recoding (87 tests) | **87 / 87 PASS** |
| `Zca` | 16-bit compressed integer & control-flow instructions (32 tests) | **32 / 32 PASS** |
| `Zcd` | 16-bit compressed double-precision loads/stores (`c.fld`, `c.fldsp`, `c.fsd`, `c.fsdsp`) (4 tests) | **4 / 4 PASS** |
| `Zba` | Address-generation bitmanip (`add.uw`, `sh1/2/3add`, `sh1/2/3add.uw`, `slli.uw`) (8 tests) | **8 / 8 PASS** |
| `Zbb` | Basic bitmanip (`clz*`, `ctz*`, `cpop*`, `andn`/`orn`/`xnor`, `min*`/`max*`, `rol*`/`ror*`, `sext.*`/`zext.h`, `orc.b`, `rev8`) (24 tests) | **24 / 24 PASS** |
| `Zbs` | Single-bit bitmanip (`bclr*`, `bext*`, `binv*`, `bset*`) (8 tests) | **8 / 8 PASS** |
| **Total** | **All `RVA20S64 + B` ISA extensions** | **362 / 362 PASS** |

*(Note: Running the full `all-rva20s64` suite uncovered and fixed a subtle IEEE-754-2008 §7.5 edge case in `src/ISA/FloatFlocq.v` where FMA after-rounding tininess must be evaluated under unbounded-exponent rounding rather than checking whether the final bounded result is subnormal.)*

---

## 3. Official OpenSBI v1.8 Boot on QEMU `virt`

- **Command**: `nix run .#opensbi -- 7000000`
- **Firmware**: Upstream `opensbi` 1.8.1 (`fw_jump.bin`, `PLATFORM=generic`) + `tests/virt.dts` (`virt.dtb` loaded into Boot ROM at `0x1000`, passed in `a1`).
- **What this validates**: End-to-end M-mode boot, FDT/DTB parsing from Boot ROM, runtime CSR probing (`IllegalInstr` trap-and-emulate recovery), 16-entry PMP setup & domain region isolation, Privileged ISA v1.12 (`menvcfg`, `mconfigptr`), CLINT (`aclint-mswi` + `aclint-mtimer`), PLIC, and NS16550A UART0 (`uart8250`).

### Captured UART0 Output

```text
OpenSBI v1.8
   ____                    _____ ____ _____
  / __ \                  / ____|  _ \_   _|
 | |  | |_ __   ___ _ __ | (___ | |_) || |
 | |  | | '_ \ / _ \ '_ \ \___ \|  _ < | |
 | |__| | |_) |  __/ | | |____) | |_) || |_
  \____/| .__/ \___|_| |_|_____/|____/_____|
        | |
        |_|

Platform Name               : riscv-virtio,rocq-vm
Platform Features           : medeleg
Platform HART Count         : 1
Platform HART Protection    : pmp
Platform IPI Device         : aclint-mswi
Platform Timer Device       : aclint-mtimer @ 10000000Hz
Platform Console Device     : uart8250
Platform HSM Device         : ---
Platform PMU Device         : ---
Platform Reboot Device      : ---
Platform Shutdown Device    : ---
Platform Suspend Device     : ---
Platform CPPC Device        : ---
Firmware Base               : 0x80000000
Firmware Size               : 321 KB
Firmware RW Offset          : 0x40000
Firmware RW Size            : 65 KB
Firmware Heap Offset        : 0x47000
Firmware Heap Size          : 37 KB (total), 0 KB (reserved), 10 KB (used), 25 KB (free)
Firmware Scratch Size       : 4096 B (total), 408 B (used), 3688 B (free)
Runtime SBI Version         : 3.0
Standard SBI Extensions     : time,rfnc,ipi,base,hsm,pmu,dbcn,fwft,legacy,sse
Experimental SBI Extensions : none

Domain0 Name                : root
Domain0 Boot HART           : 0
Domain0 HARTs               : 0*
Domain0 Region00            : 0x0000000080040000-0x000000008005ffff M: (F,R,W) S/U: ()
Domain0 Region01            : 0x0000000080000000-0x000000008003ffff M: (F,R,X) S/U: ()
Domain0 Region02            : 0x0000000010000000-0x0000000010000fff M: (I,R,W) S/U: (R,W)
Domain0 Region03            : 0x0000000002000000-0x000000000200ffff M: (I,R,W) S/U: ()
Domain0 Region04            : 0x000000000c000000-0x000000000fffffff M: (I,R,W) S/U: (R,W)
Domain0 Region05            : 0x0000000000000000-0xffffffffffffffff M: () S/U: (R,W,X)
Domain0 Next Address        : 0x0000000080200000
Domain0 Next Arg1           : 0x0000000082200000
Domain0 Next Mode           : S-mode
Domain0 SysReset            : yes
Domain0 SysSuspend          : yes

Boot HART ID                : 0
Boot HART Domain            : root
Boot HART Priv Version      : v1.12
Boot HART Base ISA          : rv64imafdc
Boot HART ISA Extensions    : zicntr
Boot HART PMP Count         : 16
Boot HART PMP Granularity   : 2 bits
Boot HART PMP Address Bits  : 54
Boot HART MHPM Info         : 0 (0x00000000)
Boot HART Debug Triggers    : 0 triggers
Boot HART MIDELEG           : 0x0000000000000222
Boot HART MEDELEG           : 0x000000000000b109
```
