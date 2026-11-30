{
  lib,
  ocamlPackages,
  ott,
  gmp,
  z3,
  makeWrapper,
  src,
}:

let
  sailPackages = [
    "sail_maker"
    "libsail"
    "sail_ocaml_backend"
    "sail_c_backend"
    "sail_smt_backend"
    "sail_sv_backend"
    "sail_lem_backend"
    "sail_coq_backend"
    "sail_lean_backend"
    "sail_output"
    "sail_latex_backend"
    "sail_doc_backend"
    "sail"
  ];
  packageList = lib.concatStringsSep "," sailPackages;
in
ocamlPackages.buildDunePackage {
  pname = "sail";
  version = "0.20.3-sail2";
  inherit src;

  outputs = [ "out" ];

  nativeBuildInputs = [
    ott
    makeWrapper
    ocamlPackages.lem
    ocamlPackages.menhir
  ];

  propagatedBuildInputs = [
    gmp
    ocamlPackages.base64
    ocamlPackages.dune-site
    ocamlPackages.lem
    ocamlPackages.linenoise
    ocamlPackages.linksem
    ocamlPackages.menhirLib
    ocamlPackages.omd
    ocamlPackages.pprint
    ocamlPackages.yojson
    ocamlPackages.zarith
  ];

  dontUseDuneSubst = true;

  buildPhase = ''
    runHook preBuild
    dune build -p ${packageList} -j $NIX_BUILD_CORES
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    dune install --prefix=$out --libdir=$OCAMLFIND_DESTDIR ${lib.concatStringsSep " " sailPackages}
    wrapProgram $out/bin/sail \
      --prefix PATH : ${lib.makeBinPath [ z3 ]}
    runHook postInstall
  '';

  doCheck = false;
}
