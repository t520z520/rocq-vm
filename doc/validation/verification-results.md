# Recorded runner results

These are historical runs of compiled programs on the extracted OCaml
implementation. They exercise selected paths through the runner. For
formal results see [Sail proof status](../dev/sail-equivalence-status.md).
For current commands see [the runner guide](runner-and-tests.md).

## UART smoke tests

- **Command**: `nix run .#smoke` (also `nix flake check`)
- **Transport**: Pure NS16550A UART0 (`0x10000000`, `tests/uart-env/`), **no HTIF**
- **Result**: **27 passed, 0 failed** across `RV64I`, `M`, `A` (`Zaamo` + `Zalrsc`), `F` (Flocq), `D` (Flocq), and `C` (`Zca` + `Zcd`).

---

## Architectural self-checks

- **Command**: `nix run .#arch-test -- --preset all-rva20s64`
- **Methodology**: Each test is compiled twice:
  1. Against Sail macros and executed on `sail_riscv_sim` (`pkgs.sail-riscv`) to generate golden 8-byte-granular `.sig` signatures.
  2. In `RVTEST_SELFCHECK` mode against `tests/arch-env/` (pure NS16550A UART0, no HTIF) and executed on `rocq-vm-run`.
The historical report records **362 passes and 0 failures**. Its original
per-extension rows totalled 317. The table below counts input files in
the pinned test tree at `b315950e09ae873efdcdd4b664437cdd0e634954`.
The historical rows listed 68 F and 87 D tests. The pinned tree contains
84 F and 116 D files. A recount cannot establish individual historical
pass results.

| Selection | Source files |
| --- | ---: |
| I | 51 |
| M | 13 |
| Zaamo | 18 |
| Zalrsc | 4 |
| F | 84 |
| D | 116 |
| Zca | 32 |
| Zcd | 4 |
| Zba | 8 |
| Zbb | 24 |
| Zbs | 8 |
| **Total** | **362** |

To reproduce the inventory inside `nix develop`, use the same directories
as [the preset](../../nix/rocq-vm.nix).

```bash
for ext in I M Zaamo Zalrsc F D Zca Zcd Zba Zbb Zbs; do
  files=("$RISCV_ARCH_TEST_SRC/tests/rv64i/$ext"/*.S)
  printf '%s %s\n' "$ext" "${#files[@]}"
done
```

*(Note: Running the full `all-rva20s64` suite uncovered and fixed a subtle IEEE-754-2008 §7.5 edge case in `src/ISA/FloatFlocq.v` where FMA after-rounding tininess must be evaluated under unbounded-exponent rounding rather than checking whether the final bounded result is subnormal.)*

---

## OpenSBI on the extracted virt-style board

- **Command**: `nix run .#opensbi -- 7000000`
- **Firmware**: Upstream `opensbi` 1.8.1 (`fw_jump.bin`, `PLATFORM=generic`) + `tests/virt.dts` (`virt.dtb` loaded into Boot ROM at `0x1000`, passed in `a1`).
The UART capture reports a single boot hart, a UART console, timer and interrupt devices, PMP parameters and an S-mode handoff address. It does not show the next payload running.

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

This transcript records emitted firmware output and the configuration reached
in that run. It is not a comprehensive OpenSBI compatibility result or a
validation of all privileged ISA, interrupt, PMP, or DTB cases.
