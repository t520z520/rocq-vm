{
  description = "rocq-vm - Small-step operational semantics of a QEMU virt-style RISC-V machine in Rocq";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

    # Sail2 branch has the Typ_tuple register fix missing in 0.20.3.
    sail-src = {
      url = "github:rems-project/sail/sail2";
      flake = false;
    };

    # Fork with num_triggers = 0 support for static --config typechecking.
    sail-riscv = {
      url = "github:t520z520/sail-riscv/fix-sdtrig-zero-triggers";
      flake = false;
    };

    # Rocq support library for Sail (SailStdpp).
    coq-sail = {
      url = "github:rems-project/coq-sail";
      flake = false;
    };

    # Official RISC-V ISA tests (UART-based smoke verification, no HTIF).
    riscv-tests = {
      url = "github:riscv-software-src/riscv-tests";
      flake = false;
    };

    # Official RISC-V Architectural Certification Test Suite.
    riscv-arch-test = {
      url = "github:riscv/riscv-arch-test";
      flake = false;
    };

    # MIT xv6-riscv teaching OS (targets QEMU virt: CLINT, PLIC, UART, virtio-blk, Sv39).
    xv6-riscv = {
      url = "github:mit-pdos/xv6-riscv";
      flake = false;
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      sail-src,
      sail-riscv,
      coq-sail,
      riscv-tests,
      riscv-arch-test,
      xv6-riscv,
    }:
    let
      supportedSystems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs supportedSystems;

      mkPerSystem =
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          rocqPkgs = pkgs.rocqPackages_9_1;
          sailPkg = pkgs.callPackage ./nix/sail.nix { src = sail-src; };
          rocqSailStdpp = rocqPkgs.callPackage ./nix/rocq-sail-stdpp.nix { src = coq-sail; };

          rocqSailRiscvSrc = pkgs.stdenv.mkDerivation {
            name = "rocq-sail-riscv-src";
            dontUnpack = true;

            nativeBuildInputs = [ sailPkg ];

            # Selecting the parent module "extensions" is not recursive.
            # Keep disabled-extension dispatch clauses; the JSON controls enablement.
            buildPhase = ''
              runHook preBuild

              export Z3_CACHE="$TMPDIR/sail_smt_cache"
              mkdir -p "$out"

              cp -r "${sail-riscv}/model" ./model
              chmod -R u+w ./model

              cd ./model
              patch -p1 --fuzz=0 <<'SAIL_RESERVATION_PATCH'
              --- a/sys/sys_reservation.sail
              +++ b/sys/sys_reservation.sail
              @@ -9,11 +9,3 @@
              -// Reservation handling for LR/SC.
              -//
              -// The reservation state is maintained external to the model since the
              -// reservation behavior is platform-specific anyway and maintaining
              -// this state outside the model simplifies the concurrency analysis.
              -//
              -// These externs are defined here in the system module since
              -// reservation cancellation can happen on xRET if the corresponding
              -// config option is enabled (see `platform.reservation.invalidate_on_xret`).
              -// Ideally, the platform should get more visibility into
              -// where cancellation can be performed.
              +// The Rocq interpreter needs explicit reservation state. This register
              +// implements the single-hart runtime's address, validity and granule check.
              +register rocq_reservation_addr : option(physaddrbits) = None()
              @@ -21,4 +13,23 @@
              -val load_reservation = impure {interpreter: "Platform.load_reservation", cpp: "load_reservation", c: "load_reservation", lem: "load_reservation"} : forall 'n, 0 < 'n < max_mem_access . (/* addr */ physaddrbits, /* width */ int('n)) -> unit
              -val match_reservation = pure {interpreter: "Platform.match_reservation", cpp: "match_reservation", c: "match_reservation", lem: "match_reservation"} : physaddrbits -> bool
              -val cancel_reservation = impure {interpreter: "Platform.cancel_reservation", cpp: "cancel_reservation", c: "cancel_reservation", lem: "cancel_reservation"} : unit -> unit
              -val valid_reservation = pure {interpreter: "Platform.valid_reservation", cpp: "valid_reservation", c: "valid_reservation", lem: "valid_reservation"} : unit -> bool
              +function load_reservation forall 'n, 0 < 'n < max_mem_access .
              +    (addr : physaddrbits, width : int('n)) -> unit = {
              +  let granule = plat_reservation_set_size_exp;
              +  assert((addr >> granule) == ((addr + (width - 1)) >> granule));
              +  rocq_reservation_addr = Some(addr)
              +}
              +
              +function match_reservation(addr : physaddrbits) -> bool =
              +  match rocq_reservation_addr {
              +    None() => false,
              +    Some(old) =>
              +      if plat_reservation_require_exact_addr_match then addr == old
              +      else (addr >> plat_reservation_set_size_exp) == (old >> plat_reservation_set_size_exp),
              +  }
              +
              +function cancel_reservation() -> unit =
              +  rocq_reservation_addr = None()
              +
              +function valid_reservation() -> bool =
              +  match rocq_reservation_addr {
              +    None() => false,
              +    Some(_) => true,
              +  }
              --- a/postlude/step.sail
              +++ b/postlude/step.sail
              @@ -35 +35,6 @@
              -  match (wr, valid_reservation(), exit_wait) {
              +  // WFI does not consult the LR/SC reservation.
              +  let reserved : bool = match wr {
              +    WAIT_WFI => false,
              +    _ => valid_reservation(),
              +  };
              +  match (wr, reserved, exit_wait) {
              SAIL_RESERVATION_PATCH
              sail \
                --verbose 1 \
                --strict-var --strict-bitvector --strict-exponentials \
                -D PRINT_EFFECTS \
                --config "${./config/rocq-hart.json}" \
                --rocq \
                --rocq-undef-axioms \
                --rocq-lib riscv_extras \
                --rocq-output-dir "$out" \
                --memo-z3 \
                --memo-z3-path "$Z3_CACHE" \
                -o sail_riscv \
                --all-modules \
                riscv.sail_project

              cp "${sail-riscv}/handwritten_support/riscv_extras.v" "$out/riscv_extras.v"
              cat > "$out/_CoqProject" <<'EOF'
              -R . Riscv
              riscv_extras.v
              sail_riscv_types.v
              sail_riscv.v
              EOF

              runHook postBuild
            '';

            dontInstall = true;
          };

          rocqSailRiscv = rocqPkgs.mkRocqDerivation {
            pname = "rocq-sail-riscv";
            version = "dev";
            src = ./vendor/rocq-sail-riscv;

            propagatedBuildInputs = [
              rocqPkgs.stdlib
              rocqPkgs.stdpp
              rocqSailStdpp
            ];

            configurePhase = ''
              runHook preConfigure
              rocq makefile -f _CoqProject -o Makefile
              runHook postConfigure
            '';
          };

          rocqVm = import ./nix/rocq-vm.nix {
            inherit
              pkgs
              rocqPkgs
              riscv-tests
              riscv-arch-test
              xv6-riscv
              ;
            src = self;
          };
        in
        {
          packages =
            {
              sail = sailPkg;
              rocq-sail-stdpp = rocqSailStdpp;
              rocq-sail-riscv-src = rocqSailRiscvSrc;
              rocq-sail-riscv = rocqSailRiscv;
              default = rocqVm.packages.rocq-vm;
            }
            // rocqVm.packages;

          apps =
            {
              gen-rocq = {
                type = "app";
                program = pkgs.lib.getExe (
                  pkgs.writeShellApplication {
                    name = "gen-rocq";
                    text = ''
                      set -euo pipefail
                      OUT_DIR="$PWD/vendor/rocq-sail-riscv"
                      rm -rf "$OUT_DIR"
                      mkdir -p "$OUT_DIR"
                      cp -L "${rocqSailRiscvSrc}"/* "$OUT_DIR/"
                      chmod -R u+w "$OUT_DIR"
                      echo "Exported Sail RISC-V Rocq sources to: $OUT_DIR"
                    '';
                  }
                );
              };
            }
            // rocqVm.apps;

          checks = rocqVm.checks;

          devShell = pkgs.mkShell {
            packages = [
              rocqPkgs.rocq-core
              rocqPkgs.stdlib
              rocqPkgs.stdpp
              rocqPkgs.flocq
              rocqPkgs.vsrocq-language-server
              rocqSailStdpp
              rocqSailRiscv
              pkgs.ocaml
              pkgs.ocamlPackages.ocaml-lsp
              pkgs.ocamlformat
              pkgs.pkgsCross.riscv64-embedded.buildPackages.gcc
              pkgs.dtc
              pkgs.git
            ];
            RISCV_TESTS_SRC = "${riscv-tests}";
            RISCV_ARCH_TEST_SRC = "${riscv-arch-test}";
            XV6_RISCV_SRC = "${xv6-riscv}";
          };
        };
    in
    {
      packages = forAllSystems (system: (mkPerSystem system).packages);
      apps = forAllSystems (system: (mkPerSystem system).apps);
      checks = forAllSystems (system: (mkPerSystem system).checks);
      devShells = forAllSystems (system: {
        default = (mkPerSystem system).devShell;
      });
    };
}
