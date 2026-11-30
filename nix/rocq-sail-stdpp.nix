{
  lib,
  mkRocqDerivation,
  rocq-core,
  stdlib,
  stdpp,
  src,
}:

mkRocqDerivation {
  pname = "rocq-sail-stdpp";
  version = "0.20.3";
  inherit src;

  propagatedBuildInputs = [
    stdlib
    stdpp
  ];

  preConfigure = ''
    cd src-stdpp
    cat > _CoqProject <<'EOF'
    -R . SailStdpp
    Inhabited.v
    MachineWordInterface.v
    TypeCasts.v
    MachineWord.v
    Values.v
    GenericValue.v
    Instances.v
    Instr_kinds.v
    Values_lemmas.v
    String.v
    Prompt_monad.v
    Prompt.v
    State.v
    State_monad.v
    State_lemmas.v
    State_monad_lemmas.v
    State_lifting.v
    Hoare.v
    Undefined.v
    Operators_mwords.v
    Base.v
    Real.v
    Impl_base.v
    ConcurrencyInterfaceBuiltins.v
    ConcurrencyInterfaceTypes.v
    ConcurrencyInterface.v
    ConcurrencyInterfaceTypesV2.v
    ConcurrencyInterfaceBuiltinsV2.v
    ConcurrencyInterfaceV2.v
    EOF
  '';

  configurePhase = ''
    runHook preConfigure
    rocq makefile -f _CoqProject -o Makefile
    runHook postConfigure
  '';

  meta = {
    description = "Support library for Sail in Rocq using stdpp bitvectors";
    license = lib.licenses.bsd2;
  };
}
