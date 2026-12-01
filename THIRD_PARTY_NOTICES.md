# Third-Party Notices

`rocq-vm` derives configuration from, generates Rocq definitions from, and builds
on several third-party projects. This document records those components, their
licenses, and the copyright notices and license texts that must be retained when
redistributing this repository or artifacts built from it. Exact pinned
revisions are recorded in `flake.lock`.

> **Scope.** This document covers third-party components only. It does not grant
> rights to `rocq-vm`'s own files beyond any top-level `LICENSE` file in this
> repository.

## Summary

| Component | Upstream | License | How it is used |
| --- | --- | --- | --- |
| RISC-V Sail model (`sail-riscv`) | [`riscv/sail-riscv`](https://github.com/riscv/sail-riscv) (via [`t520z520/sail-riscv`](https://github.com/t520z520/sail-riscv), `fix-sdtrig-zero-triggers`) | BSD-2-Clause | Source model for `rocq-sail-riscv-src` / `rocq-sail-riscv` and `riscv_extras.v` |
| `riscv-arch-test` | [`riscv/riscv-arch-test`](https://github.com/riscv/riscv-arch-test) (`act4`) | BSD-3-Clause OR Apache-2.0 (dual); `rocq-vm` elects **Apache-2.0** | `config/rocq-hart.json` is derived from `config/sail/sail-RVA20S64/sail.json` and modified |
| Sail compiler | [`rems-project/sail`](https://github.com/rems-project/sail) (`sail2`) | BSD-2-Clause, with file-level exceptions | Build-time only, via `nix/sail.nix` |
| `coq-sail` (`rocq-sail-stdpp` / `SailStdpp`) | [`rems-project/coq-sail`](https://github.com/rems-project/coq-sail) | BSD-2-Clause | Built by `nix/rocq-sail-stdpp.nix`; imported by generated Rocq files |
| `nixpkgs` | [`NixOS/nixpkgs`](https://github.com/NixOS/nixpkgs) (`nixos-26.11`) | MIT | Build inputs and `devShells.default`; not vendored |
| Rocq (`rocq-core`) & `stdlib` | provided by `nixpkgs` | LGPL-2.1-only | Rocq compiler and standard library; not vendored |
| `stdpp` | provided by `nixpkgs` (`rocq-iris/stdpp`) | BSD-3-Clause | Bitvector & finite-map/countable library imported by `src/` and `SailStdpp` |
| `Flocq` (`4.2.2`) | provided by `nixpkgs` (`flocq`) | LGPL-3.0-or-later | IEEE-754 formalization imported by `src/ISA/FloatFlocq.v` and extracted into `rocq-vm-run` |
| `riscv-tests` | [`riscv-software-src/riscv-tests`](https://github.com/riscv-software-src/riscv-tests) | BSD-3-Clause | Upstream ISA test suite compiled for `smoke-bins` / `nix run .#smoke`; not vendored |
| `xv6-riscv` | [`mit-pdos/xv6-riscv`](https://github.com/mit-pdos/xv6-riscv) | MIT | Upstream teaching OS compiled for `nix run .#xv6`; not vendored |
| `OpenSBI` | provided by `nixpkgs` (`pkgsCross.riscv64.opensbi`) | BSD-2-Clause | Upstream M-mode firmware booted by `nix run .#opensbi`; not vendored |
| `sail_riscv_sim`, `OCaml`, `dtc`, `riscv64-none-elf-gcc` | provided by `nixpkgs` | BSD-2-Clause / LGPL-2.1 / GPL-2.0 / GPL-3.0 | Build/test-time tools for runner extraction, DTB, and test compilation; not vendored |
| Z3 | provided by `nixpkgs` | MIT | Build-time only (Sail typechecking) |
| Git | provided by `nixpkgs` | GPL-2.0-only | `devShells.default` only |

Transitive build-time dependencies pulled in by `nix/sail.nix` (`sail_maker`,
`libsail`, the Sail backends, `ott`, OCaml, and the OCaml packages `lem`,
`menhir`, `zarith`, `yojson`, `pprint`, `omd`, `base64`, `dune-site`,
`linenoise`, `linksem`, plus GMP and Z3) are supplied by `nixpkgs` under their
own licenses. They are not part of this repository and are not distributed with
it.

---

## 1. RISC-V Sail model (`sail-riscv`)

The generated Rocq files (`sail_riscv_types.v`, `sail_riscv.v`) are a mechanical
translation of the `sail-riscv` Sail sources produced by `sail --rocq`, and
`riscv_extras.v` is copied from `handwritten_support/riscv_extras.v` (retaining
its upstream SPDX header). This copyright notice and license must be retained
when redistributing the generated model.

The `sail-riscv` input currently points at `t520z520/sail-riscv`
(`fix-sdtrig-zero-triggers`, pinned in `flake.lock`) for `num_triggers = 0`
static `--config` typechecking support.

Upstream copyright notice:

```text
Copyright (c) 2017-2025
   ahadali5000
   Alasdair Armstrong
   Alexander Richardson
   Aril Computer Corp., for contributions by Scott Johnson
   Ben Marshall
   Bicheng Yang
   Bilal Sakhawat
   Brian Campbell
   Chris Casinghino
   Christopher Pulte
   Codasip, for contributions by Tim Hutt, Martin Berger and Ben Fletcher
   dylux
   eroom1966
   Google LLC, for contributions by its employees
   Hesham Almatary
   Jan Henrik Weinstock
   Jessica Clarke
   Jon French
   Jordan Carlin
   Martin Berger
   Michael Sammler
   Microsoft, for contributions by Robert Norton-Wright and Nathaniel Wesley Filardo
   Muhammad Bilal Sakhawat
   Nathaniel Wesley Filardo
   Paul A. Clarke
   Peter Rugg
   Peter Sewell
   Philipp Tomsich
   Prashanth Mundkur
   Rafael Sene
   Rishiyur S. Nikhil (Bluespec, Inc.)
   Robert Norton-Wright
   Scott Johnson (Aril Inc.)
   Shaked Flur
   Thibaut Pérami
   Thomas Bauereiss
   VRULL GmbH, for contributions by its employees
   William McSpaddden
   Xinlai Wan

All rights reserved.

This software was developed by the above within the Rigorous
Engineering of Mainstream Systems (REMS) project, partly funded by
EPSRC grant EP/K008528/1, at the Universities of Cambridge and
Edinburgh.

This software was developed by SRI International and the University of
Cambridge Computer Laboratory (Department of Computer Science and
Technology) under DARPA/AFRL contract FA8650-18-C-7809 ("CIFV"), and
under DARPA contract HR0011-18-C-0016 ("ECATS") as part of the DARPA
SSITH research programme.

This project has received funding from the European Research Council
(ERC) under the European Union's Horizon 2020 research and innovation
programme (grant agreement 789108, ELVER).
```

License: **BSD-2-Clause** (full text in [Appendix B](#appendix-b-bsd-2-clause-license)).

---

## 2. `riscv-arch-test`

`config/rocq-hart.json` is derived from `config/sail/sail-RVA20S64/sail.json` in
[`riscv/riscv-arch-test`](https://github.com/riscv/riscv-arch-test) (`act4`).
`rocq-vm` modified it by disabling optional RVA20S64 extensions (`Zihpm`,
`Sv48`) and adding configuration schema fields required by the pinned
`sail-riscv` revision.

Upstream configuration files are dual-licensed under `BSD-3-Clause OR Apache-2.0`.
`rocq-vm` elects and redistributes `config/rocq-hart.json` under **Apache-2.0**
(full text in [Appendix A](#appendix-a-apache-license-20)). No upstream `NOTICE`
file is present for this component, so Apache-2.0 Section 4(d) imposes no
additional attribution text beyond the license and modification notices retained
in `config/rocq-hart.json`.

---

## 3. Sail compiler (`rems-project/sail`)

The Sail compiler is built from `rems-project/sail` (`sail2` branch, pinned in
`flake.lock`) by `nix/sail.nix` and is used only at generation time.

Upstream copyright notice:

```text
Copyright (c) 2013-2025
  Kathyrn Gray
  Shaked Flur
  Stephen Kell
  Gabriel Kerneis
  Robert Norton-Wright
  Christopher Pulte
  Peter Sewell
  Alasdair Armstrong
  Brian Campbell
  Thomas Bauereiss
  Anthony Fox
  Jon French
  Dominic Mulligan
  Stephen Kell
  Mark Wassell
  Alastair Reid (Arm Ltd)

All rights reserved.
```

License: **BSD-2-Clause** (full text in [Appendix B](#appendix-b-bsd-2-clause-license)),
with file-level exceptions documented in upstream
[`THIRD_PARTY_FILES.md`](https://github.com/rems-project/sail/blob/sail2/THIRD_PARTY_FILES.md)
(`src/lib/visitor.ml` and `src/lib/jib_visitor.ml` are BSD-3-Clause;
`doc/asciidoc/manual.css`, `lib/cJSON.c`, and `lib/cJSON.h` are MIT). The
`aarch64/` ASL-derived sources and `etc/logo/` artwork are not used to build the
RISC-V model.

---

## 4. `coq-sail` (`rocq-sail-stdpp` / `SailStdpp`)

The Rocq support library `SailStdpp` is built from
[`rems-project/coq-sail`](https://github.com/rems-project/coq-sail) (pinned in
`flake.lock`) by `nix/rocq-sail-stdpp.nix`, and is imported by
`sail_riscv_types.v` and `sail_riscv.v`.

Upstream copyright notice:

```text
Copyright (c) 2013-2025
  Kathyrn Gray
  Shaked Flur
  Stephen Kell
  Gabriel Kerneis
  Robert Norton-Wright
  Christopher Pulte
  Peter Sewell
  Alasdair Armstrong
  Brian Campbell
  Thomas Bauereiss
  Anthony Fox
  Jon French
  Dominic Mulligan
  Stephen Kell
  Mark Wassell
  Alastair Reid (Arm Ltd)

All rights reserved.

This work was partially supported by EPSRC grant EP/K008528/1 REMS: Rigorous
Engineering for Mainstream Systems, an ARM iCASE award, EPSRC IAA KTF funding,
and donations from Arm. This project has received funding from the European
Research Council (ERC) under the European Union's Horizon 2020 research and
innovation programme (grant agreement No 789108, ELVER).

This software was developed by SRI International and the University of
Cambridge Computer Laboratory (Department of Computer Science and Technology)
under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV") and FA8750-10-C-0237
("CTSRD").

This work was supported by the UK Industrial Strategy Challenge Fund (ISCF)
under the Digital Security by Design (DSbD) Programme, to deliver a DSbDtech
enabled digital platform (grant 105694).

This work was funded in part by UK Research and Innovation (UKRI) under the UK
government's Horizon Europe funding guarantee for ERC-AdG-2022, EP/Y035976/1
SAFER.
```

License: **BSD-2-Clause** (full text in [Appendix B](#appendix-b-bsd-2-clause-license)).

---

## 5. Rocq, `stdlib`, `stdpp`, `Flocq`, and Build/Test Tools

The following components are provided by `nixpkgs` (`nixos-26.11`, pinned in
`flake.lock`) and are not vendored in this repository:

| Component | License | Notes |
| --- | --- | --- |
| `nixpkgs` | MIT | Flake input in `flake.lock` |
| `rocq-core`, `stdlib` | LGPL-2.1-only | Rocq compiler and standard library |
| `stdpp` | BSD-3-Clause | `rocq-iris/stdpp` (including `stdpp.bitvector`); text in [Appendix C](#appendix-c-bsd-3-clause-license) |
| `Flocq` (`4.2.2`) | LGPL-3.0-or-later | IEEE-754 formalization imported by `src/ISA/FloatFlocq.v` |
| `OpenSBI` (`pkgsCross.riscv64.opensbi`) | BSD-2-Clause | Upstream M-mode firmware booted by `nix run .#opensbi`; text in [Appendix B](#appendix-b-bsd-2-clause-license) |
| `sail-riscv` (`sail_riscv_sim`) | BSD-2-Clause | Reference simulator used by `nix run .#arch-test` to generate golden `.sig` signatures |
| `OCaml`, `dtc`, `riscv64-none-elf-gcc` | LGPL-2.1 / GPL-2.0 / GPL-3.0 | Runner compilation, Device Tree compilation, and RISC-V test cross-compilation |
| Z3 | MIT | Build-time constraint solver used by Sail |
| Git | GPL-2.0-only | `devShells.default` |

---

## 6. Additional Flake Test & Target Inputs (`riscv-tests`, `xv6-riscv`)

Pinned in `flake.lock` (`flake = false`) and used exclusively by Nix test/boot
derivations (`nix/rocq-vm.nix`); their source trees are not vendored in this
repository:

- **`riscv-tests`** ([`riscv-software-src/riscv-tests`](https://github.com/riscv-software-src/riscv-tests)): **BSD-3-Clause** (full text in [Appendix C](#appendix-c-bsd-3-clause-license)).
- **`xv6-riscv`** ([`mit-pdos/xv6-riscv`](https://github.com/mit-pdos/xv6-riscv)): **MIT**.

---

## Maintaining this file

Update this file whenever dependencies, upstream licenses, or
`config/rocq-hart.json` attribution change (exact revisions are tracked in
`flake.lock`).

---

## Appendix A: Apache License 2.0

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS
```

---

## Appendix B: BSD 2-Clause License

This text applies to each component above identified as BSD-2-Clause
(`sail-riscv`, Sail compiler, and `coq-sail`), together with the copyright
notices reproduced in their sections.

```text
Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:

1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in
   the documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF
USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
SUCH DAMAGE.
```

---

## Appendix C: BSD 3-Clause License

This text applies to `stdpp` (`rocq-iris/stdpp`).

```text
Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:
    * Redistributions of source code must retain the above copyright
      notice, this list of conditions and the following disclaimer.
    * Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions and the following disclaimer in the
      documentation and/or other materials provided with the distribution.
    * Neither the name of the copyright holder nor the names of its
      contributors may be used to endorse or promote products derived from
      this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
