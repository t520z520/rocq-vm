# rocq-vm

RISC-V **RVA20S64** formal operational semantics in **Rocq**, generated from [Sail RISC-V](https://github.com/riscv/sail-riscv) via Nix Flakes.

## Flake Outputs

- `packages.<system>.rva20s64-rocq` (default): Generates `rva20s64_types.v` and `rva20s64.v` from `sail-riscv` using `config/rva20s64.json`, and compiles them with `rocq c` against `SailStdpp` (`rocq-sail-stdpp`).
- `packages.<system>.rva20s64-rocq-src`: Only the generated `.v` files (`rva20s64_types.v`, `rva20s64.v`, `riscv_extras.v`, `_CoqProject`).
- `packages.<system>.rocq-sail-stdpp`: Rocq support library (`SailStdpp`) built from `rems-project/coq-sail`.
- `apps.<system>.gen-rocq`: Materializes the generated `.v` files into `./generated/`.
- `devShells.<system>.default`: Rocq 9.1 environment with `stdlib`, `stdpp`, `SailStdpp`, and compiled `Riscv` (`rva20s64_types`, `rva20s64`) on `ROCQPATH`.

## Quick Start

```bash
# Build and typecheck the generated RVA20S64 Rocq model
nix build

# Materialize generated .v files into ./generated/ for inspection
nix run .#gen-rocq

# Enter Rocq development shell
nix develop
```
