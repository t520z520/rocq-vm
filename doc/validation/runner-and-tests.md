# Runner and test suites

The runner is an optional executable harness around the Rocq machine model. The
project's primary artifacts are the Rocq definitions and proofs; the runner and
the integration suites provide ways to exercise selected behavior with compiled
RISC-V programs. They do not replace formal proofs or establish complete ISA or
platform compliance.

## Build and verification entry points

Run these commands from the repository root in an environment with Nix flakes
enabled:

| Command | Purpose |
| --- | --- |
| `nix build` | Build/typecheck the default Rocq package. |
| `nix build .#rocq-vm-runner` | Build the extracted OCaml runner. |
| `nix run .#smoke` | Run the configured 27-binary `riscv-tests` smoke set. |
| `nix flake check` | Run the Nix check, which includes the smoke suite. |
| `nix run .#arch-test -- --preset quick` | Run the default small architectural self-check selection. |
| `nix run .#arch-test -- --preset extended` | Run the larger 44-test selection. |
| `nix run .#arch-test -- --preset all-rva20s64` | Run the configured full 362-test selection. |
| `nix run .#opensbi` | Boot the packaged OpenSBI firmware image. |
| `nix run .#xv6` | Boot the packaged xv6 kernel with its disk image. |
| `nix run .#run -- <binary.bin> [options]` | Run a raw RISC-V binary with the extracted model. |

The recorded outcomes and their scope are in [verification-results.md](verification-results.md).
The flake definitions in `flake.nix` and `nix/rocq-vm.nix` are authoritative for
available packages, apps, test selections, and pinned upstream inputs.

## Runner

`rocq-vm-run` is an OCaml command-line shell for the extracted executable model
defined in `src/Exec/Runner.v`. It initializes a `qemu_virt_config`, loads a
binary at the selected entry address, and repeatedly calls `exec_sys_step`.
The executable path uses `fast_mem` and its extraction mapping to OCaml
`Bytes.t`/`Int64.t` for ROM, RAM, and disk storage. This is a runner-specific
memory implementation; it should not be read as a change to the abstract bus
and memory definitions used elsewhere in the model.

Basic invocation:

```sh
nix run .#run -- program.bin --max-steps 500000
```

Supported options (as implemented in `runner/main.ml`):

| Option | Default | Effect |
| --- | --- | --- |
| `--dtb <file>` | none | Load a DTB into the Boot ROM region beginning at `0x1000`. |
| `--disk <file>` | none | Load a disk image for virtio-blk. |
| `--harts N` | `1` | Configure the number of harts. |
| `--ram-mb N` | `128` | Configure RAM size in MiB. |
| `--entry <hex>` | `0x80000000` | Set both the binary load address and initial entry PC. |
| `--max-steps N` | `500000` | Stop after this many system steps. |
| `--test-mode` | off | Return success on a UART line equal to `PASS`; return failure on a `FAIL` line, timeout, or all-harts halt. |

Without `--test-mode`, timeout or halt returns success from the shell; inspect
the emitted UART output and diagnostic to determine what happened. Test mode
recognizes line-oriented UART results only. It is not a general process
supervisor or a standard RISC-V test protocol implementation.

## Test assets

`tests/` holds test inputs and focused checks rather than the Nix build logic.
The upstream binaries and integration applications are assembled by
`nix/rocq-vm.nix` from flake-pinned sources.

- `tests/virt.dts` describes the board DTB used by the packaged firmware runs.
- `tests/uart-env/` supplies the UART-based environment and linker script used
  to build the `riscv-tests` smoke binaries. Its pass/fail reporting uses UART,
  not HTIF.
- `tests/arch-env/` supplies macros/configuration for the architectural tests'
  UART self-check mode.
- `tests/semantics/` contains a focused aligned-store audit and its check
  script; see [tests/README.md](../../tests/README.md).

## Development shell

`nix develop` provides the tools and pinned source trees declared in the flake
for interactive work. The exact environment is defined by `flake.nix`; this
guide does not promise that arbitrary host-installed compiler/tool versions
will produce identical results.
