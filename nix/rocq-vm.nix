{
  pkgs,
  rocqPkgs,
  src,
  riscv-tests,
  riscv-arch-test,
  xv6-riscv,
}:
let
  rvEmbGcc = pkgs.pkgsCross.riscv64-embedded.buildPackages.gcc;
  rvEmbBinutils = pkgs.pkgsCross.riscv64-embedded.buildPackages.binutils;

  rocqVmLib = rocqPkgs.mkRocqDerivation {
    pname = "rocq-vm";
    version = "0.1.0";
    src = src;

    propagatedBuildInputs = [
      rocqPkgs.stdlib
      rocqPkgs.stdpp
      rocqPkgs.flocq
    ];

    configurePhase = ''
      runHook preConfigure
      cat > _CoqProject <<'EOF'
      -Q src RocqVM
      src/Base/Types.v
      src/Base/BitOps.v
      src/Base/Platform.v
      src/Bus/Interface.v
      src/ISA/Ast.v
      src/ISA/Decode.v
      src/ISA/IntArith.v
      src/ISA/FloatOps.v
      src/ISA/FloatFlocq.v
      src/ISA/PMP.v
      src/ISA/CSR.v
      src/ISA/Sv39.v
      src/ISA/Hart.v
      src/Bus/RAM.v
      src/Bus/CLINT.v
      src/Bus/PLIC.v
      src/Bus/UART.v
      src/Bus/VirtioBlk.v
      src/Machine/Virt.v
      src/Exec/FastMem.v
      src/Exec/Runner.v
      EOF
      rocq makefile -f _CoqProject -o Makefile
      runHook postConfigure
    '';
  };

  rocqVmRunner = pkgs.stdenv.mkDerivation {
    pname = "rocq-vm-runner";
    version = "0.1.0";
    src = src;

    nativeBuildInputs = [
      rocqPkgs.rocq-core
      rocqPkgs.stdlib
      rocqPkgs.stdpp
      rocqPkgs.flocq
      rocqVmLib
      pkgs.ocaml
    ];

    buildPhase = ''
      runHook preBuild
      mkdir -p runner/extracted
      rocq c src/Exec/Extract.v
      ocamlopt -O2 -I runner -I runner/extracted \
        runner/fast_bv.ml runner/fast_mem.ml \
        runner/extracted/rocq_vm.mli runner/extracted/rocq_vm.ml \
        runner/main.ml -o rocq-vm-run
      runHook postBuild
    '';

    installPhase = ''
      runHook preInstall
      mkdir -p "$out/bin"
      cp rocq-vm-run "$out/bin/rocq-vm-run"
      runHook postInstall
    '';
  };

  virtDtb = pkgs.stdenv.mkDerivation {
    pname = "rocq-vm-virt-dtb";
    version = "0.1.0";
    dontUnpack = true;
    nativeBuildInputs = [ pkgs.dtc ];
    buildPhase = ''
      mkdir -p "$out"
      dtc -I dts -O dtb "${src}/tests/virt.dts" -o "$out/virt.dtb"
    '';
    dontInstall = true;
  };

  opensbiPkg = pkgs.pkgsCross.riscv64.opensbi;

  xv6RiscvPkg = pkgs.stdenv.mkDerivation {
    pname = "xv6-riscv-bins";
    version = "0.1.0";
    src = xv6-riscv;
    nativeBuildInputs = [
      pkgs.gcc
      pkgs.perl
      rvEmbGcc
      rvEmbBinutils
    ];
    buildPhase = ''
      runHook preBuild
      make TOOLPREFIX=riscv64-none-elf- kernel/kernel fs.img -j"$NIX_BUILD_CORES"
      riscv64-none-elf-objcopy -O binary kernel/kernel kernel.bin
      runHook postBuild
    '';
    installPhase = ''
      runHook preInstall
      mkdir -p "$out"
      cp kernel.bin fs.img "$out/"
      runHook postInstall
    '';
  };

  smokeTestList = [
    "rv64ui/add"
    "rv64ui/sub"
    "rv64ui/sra"
    "rv64ui/beq"
    "rv64ui/jalr"
    "rv64ui/ld_st"
    "rv64um/mul"
    "rv64um/mulh"
    "rv64um/div"
    "rv64um/rem"
    "rv64ua/amoadd_d"
    "rv64ua/lrsc"
    "rv64uf/fadd"
    "rv64uf/fdiv"
    "rv64uf/fmadd"
    "rv64uf/fmin"
    "rv64uf/fcmp"
    "rv64uf/fclass"
    "rv64uf/fcvt"
    "rv64ud/fadd"
    "rv64ud/fdiv"
    "rv64ud/fmadd"
    "rv64ud/fmin"
    "rv64ud/fclass"
    "rv64ud/fcvt"
    "rv64ud/recoding"
    "rv64uc/rvc"
  ];

  smokeBins = pkgs.stdenv.mkDerivation {
    pname = "rocq-vm-smoke-bins";
    version = "0.1.0";
    dontUnpack = true;
    nativeBuildInputs = [
      rvEmbGcc
      rvEmbBinutils
    ];
    buildPhase = ''
      mkdir -p "$out"
      for t in ${pkgs.lib.concatStringsSep " " smokeTestList}; do
        name="''${t//\//_}"
        riscv64-none-elf-gcc \
          -march=rv64imafdc_zicsr_zifencei -mabi=lp64d \
          -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
          -I"${src}/tests/uart-env" \
          -I"${riscv-tests}/isa/macros/scalar" \
          -T"${src}/tests/uart-env/link.ld" \
          "${riscv-tests}/isa/''${t}.S" -o "''${name}.elf" 2>/dev/null
        riscv64-none-elf-objcopy -O binary "''${name}.elf" "$out/''${name}.bin"
      done
    '';
    dontInstall = true;
  };

  smokeRunnerScript = pkgs.writeShellApplication {
    name = "rocq-vm-smoke";
    text = ''
      set -euo pipefail
      MAX_STEPS="200000"
      if [[ "$#" -gt 0 && "$1" =~ ^[0-9]+$ ]]; then
        MAX_STEPS="$1"
        shift
      fi
      PASS=0
      FAIL=0
      for bin in "${smokeBins}"/*.bin; do
        name="$(basename "$bin" .bin)"
        printf "  %-18s ... " "$name"
        if out="$("${rocqVmRunner}/bin/rocq-vm-run" "$bin" --test-mode --max-steps "$MAX_STEPS" "$@" 2>&1)"; then
          printf "PASS (UART: %s)\n" "$(echo "$out" | tr -d '\r\n')"
          PASS=$((PASS + 1))
        else
          printf "FAIL (output: %s)\n" "$(echo "$out" | tr -d '\r\n')"
          FAIL=$((FAIL + 1))
        fi
      done
      echo ""
      echo "Smoke summary: $PASS passed, $FAIL failed."
      [[ "$FAIL" -eq 0 ]]
    '';
  };

  smokeCheck = pkgs.runCommand "rocq-vm-smoke-check" { } ''
    "${pkgs.lib.getExe smokeRunnerScript}"
    touch "$out"
  '';

  archTestApp = pkgs.writeShellApplication {
    name = "rocq-vm-arch-test";
    runtimeInputs = [
      rvEmbGcc
      rvEmbBinutils
      pkgs.sail-riscv
      pkgs.python3
    ];
    text = ''
      set -euo pipefail
      MAX_STEPS="500000"
      if [[ "$#" -gt 0 && "$1" =~ ^[0-9]+$ ]]; then
        MAX_STEPS="$1"
        shift
      fi

      WORK_DIR="$(mktemp -d)"
      trap 'rm -rf "$WORK_DIR"' EXIT
      SAIL_CFG="${pkgs.sail-riscv}/share/sail-riscv/config/rv64d_v128_e64.json"

      TESTS=()
      if [[ "$#" -eq 0 || "$1" == "--preset" && "''${2:-}" == "quick" ]]; then
        TESTS=(
          "I/I-add-00.S"
          "M/M-mul-00.S"
          "Zaamo/Zaamo-amoadd.d-00.S"
          "F/F-fadd.s-00.S"
          "D/D-fadd.d-00.S"
        )
      elif [[ "$1" == "--preset" && "''${2:-}" == "extended" ]]; then
        TESTS=(
          "I/I-add-00.S"
          "I/I-addi-00.S"
          "I/I-addw-00.S"
          "I/I-and-00.S"
          "I/I-auipc-00.S"
          "I/I-beq-00.S"
          "I/I-blt-00.S"
          "I/I-jalr-00.S"
          "I/I-ld-00.S"
          "I/I-sd-00.S"
          "I/I-sra-00.S"
          "I/I-sub-00.S"
          "M/M-mul-00.S"
          "M/M-mulh-00.S"
          "M/M-mulw-00.S"
          "M/M-div-00.S"
          "M/M-divu-00.S"
          "M/M-rem-00.S"
          "Zaamo/Zaamo-amoadd.d-00.S"
          "Zaamo/Zaamo-amoadd.w-00.S"
          "Zaamo/Zaamo-amomax.d-00.S"
          "Zaamo/Zaamo-amoswap.d-00.S"
          "Zalrsc/Zalrsc-lr.d-00.S"
          "Zalrsc/Zalrsc-sc.d-00.S"
          "F/F-fadd.s-00.S"
          "F/F-fclass.s-00.S"
          "F/F-fcvt.s.w-00.S"
          "F/F-fcvt.l.s-00.S"
          "D/D-fadd.d-00.S"
          "D/D-fclass.d-00.S"
          "D/D-fcvt.d.s-00.S"
          "D/D-fcvt.d.l-00.S"
          "Zca/Zca-c.add-00.S"
          "Zca/Zca-c.addi16sp-00.S"
          "Zca/Zca-c.beqz-00.S"
          "Zca/Zca-c.j-00.S"
          "Zcd/Zcd-c.fld-00.S"
          "Zcd/Zcd-c.fsd-00.S"
          "Zba/Zba-sh1add-00.S"
          "Zba/Zba-add.uw-00.S"
          "Zbb/Zbb-clz-00.S"
          "Zbb/Zbb-rev8-00.S"
          "Zbs/Zbs-bset-00.S"
          "Zbs/Zbs-bext-00.S"
        )
      elif [[ "$1" == "--preset" && "''${2:-}" == "all-rva20s64" ]]; then
        for ext in I M Zaamo Zalrsc F D Zca Zcd Zba Zbb Zbs; do
          for f in "${riscv-arch-test}/tests/rv64i/''${ext}"/*.S; do
            [[ -f "$f" ]] && TESTS+=("''${ext}/$(basename "$f")")
          done
        done
      elif [[ "$1" == "--ext" && -n "''${2:-}" ]]; then
        ext="$2"
        for f in "${riscv-arch-test}/tests/rv64i/''${ext}"/*.S; do
          [[ -f "$f" ]] && TESTS+=("''${ext}/$(basename "$f")")
        done
      else
        TESTS=("$@")
      fi

      PASS=0
      FAIL=0
      for t in "''${TESTS[@]}"; do
        name="''${t//\//_}"
        name="''${name%.S}"
        src_file="${riscv-arch-test}/tests/rv64i/''${t}"
        if [[ ! -f "$src_file" ]]; then
          echo "  $t ... SKIP (not found)"
          continue
        fi

        # 1. Compile for Sail reference signature generation
        riscv64-none-elf-gcc \
          -march=rv64imafdc_zba_zbb_zbs_zicsr_zifencei -mabi=lp64d \
          -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
          -DXLEN=64 -DFLEN=64 -DTEST_FLEN=64 -DRVTEST_SAIL_MACROS \
          -DSAIL_CLINT_BASE_ADDRESS=0x02000000 \
          -DSAIL_SIMPLE_INTERRUPT_GENERATOR_BASE_ADDRESS=0x0C000000 \
          -DSAIL_HARTID=0 \
          -DTEST_FILE="\"''${t}\"" \
          -I"${src}/tests/arch-env" \
          -I"${riscv-arch-test}/config/sail/sail-RVA20S64" \
          -I"${riscv-arch-test}/tests/env" \
          -T"${riscv-arch-test}/config/sail/sail-RVA20S64/link.ld" \
          "$src_file" -o "$WORK_DIR/''${name}_sig.elf" 2>/dev/null

        # 2. Generate golden signature with sail_riscv_sim
        sail_riscv_sim --config "$SAIL_CFG" \
          --test-signature="$WORK_DIR/''${name}.sig" \
          --signature-granularity=8 \
          "$WORK_DIR/''${name}_sig.elf" >/dev/null 2>&1

        # 3. Convert raw signature to assembler .results include
        python3 -c "
import pathlib, sys
sys.path.insert(0, '${riscv-arch-test}/framework/src')
from act.sig_modify import process_signature_file
process_signature_file(pathlib.Path('$WORK_DIR/''${name}.sig'), 64)
"

        # 4. Compile DUT self-check binary (UART0, no HTIF) & run on rocq-vm
        riscv64-none-elf-gcc \
          -march=rv64imafdc_zba_zbb_zbs_zicsr_zifencei -mabi=lp64d \
          -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
          -DXLEN=64 -DFLEN=64 -DTEST_FLEN=64 -DRVTEST_SELFCHECK \
          -DSIGNATURE_FILE="\"$WORK_DIR/''${name}.results\"" \
          -DTEST_FILE="\"''${t}\"" \
          -I"${src}/tests/arch-env" \
          -I"${riscv-arch-test}/tests/env" \
          -T"${riscv-arch-test}/config/sail/sail-RVA20S64/link.ld" \
          "$src_file" -o "$WORK_DIR/''${name}_dut.elf" 2>/dev/null
        riscv64-none-elf-objcopy -O binary "$WORK_DIR/''${name}_dut.elf" "$WORK_DIR/''${name}_dut.bin"

        printf "  %-28s ... " "$t"
        if out="$("${rocqVmRunner}/bin/rocq-vm-run" "$WORK_DIR/''${name}_dut.bin" --test-mode --max-steps "$MAX_STEPS" 2>&1)"; then
          printf "PASS\n"
          PASS=$((PASS + 1))
        else
          printf "FAIL (output: %s)\n" "$(echo "$out" | tr -d '\r\n')"
          FAIL=$((FAIL + 1))
        fi
      done
      echo ""
      echo "riscv-arch-test summary: $PASS passed, $FAIL failed."
      [[ "$FAIL" -eq 0 ]]
    '';
  };

  opensbiApp = pkgs.writeShellApplication {
    name = "rocq-vm-opensbi";
    text = ''
      set -euo pipefail
      MAX_STEPS="2000000"
      if [[ "$#" -gt 0 && "$1" =~ ^[0-9]+$ ]]; then
        MAX_STEPS="$1"
        shift
      fi
      exec "${rocqVmRunner}/bin/rocq-vm-run" \
        "${opensbiPkg}/share/opensbi/lp64/generic/firmware/fw_jump.bin" \
        --dtb "${virtDtb}/virt.dtb" \
        --max-steps "$MAX_STEPS" \
        "$@"
    '';
  };

  xv6App = pkgs.writeShellApplication {
    name = "rocq-vm-xv6";
    text = ''
      set -euo pipefail
      MAX_STEPS="5000000"
      if [[ "$#" -gt 0 && "$1" =~ ^[0-9]+$ ]]; then
        MAX_STEPS="$1"
        shift
      fi
      exec "${rocqVmRunner}/bin/rocq-vm-run" \
        "${xv6RiscvPkg}/kernel.bin" \
        --disk "${xv6RiscvPkg}/fs.img" \
        --max-steps "$MAX_STEPS" \
        "$@"
    '';
  };
in
{
  packages = {
    rocq-vm = rocqVmLib;
    rocq-vm-runner = rocqVmRunner;
    virt-dtb = virtDtb;
    opensbi = opensbiPkg;
    xv6-riscv = xv6RiscvPkg;
    smoke-bins = smokeBins;
  };
  apps = {
    run = {
      type = "app";
      program = "${rocqVmRunner}/bin/rocq-vm-run";
    };
    smoke = {
      type = "app";
      program = pkgs.lib.getExe smokeRunnerScript;
    };
    arch-test = {
      type = "app";
      program = pkgs.lib.getExe archTestApp;
    };
    opensbi = {
      type = "app";
      program = pkgs.lib.getExe opensbiApp;
    };
    xv6 = {
      type = "app";
      program = pkgs.lib.getExe xv6App;
    };
  };
  checks = {
    smoke = smokeCheck;
  };
}
