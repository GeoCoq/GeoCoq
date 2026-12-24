# GeoCoq
A formalization of geometry in Rocq (formerly Coq).

This library contains a formalization of geometry using the Rocq proof assistant. It contains both proofs about the foundations of geometry and high-level proofs in the same style as in high-school.

Details and installation instructions can be found [here](http://geocoq.github.io/GeoCoq/).

Bug reports are to be submitted [here](https://github.com/GeoCoq/GeoCoq/issues).

It is possible to contact the authors of the GeoCoq library using our [mailing list](https://groups.google.com/forum/?hl=fr#!forum/geocoq).

GeoCoq is available as [releases packages](https://github.com/coq/opam/tree/master/released).

## Building and installation

- Requirements:
  - [Rocq](https://rocq-prover.org) 9.0 or later, with its standard library (`rocq-stdlib`) 9.1 or later;
  - [Dune](https://dune.build) 3.23 or later;
  - for _GeoCoq Algebraic_ only, [Mathematical Components](https://math-comp.github.io) 2.6
    (`rocq-mathcomp-field`).

- To get the required dependencies, you can use [opam](https://opam.ocaml.org).

  - To [pin](https://opam.ocaml.org/doc/Usage.html#opam-pin) the development packages.
    - `opam pin -n .`

  - GeoCoq relies on other released packages that need to be [added](https://opam.ocaml.org/doc/Usage.html#opam-repo).
    - `opam repo add rocq-released https://rocq-prover.org/opam/released`

  - The required dependencies can now be installed:
    - `opam install ./coq-geocoq-coinc.opam --deps-only` to get the _GeoCoq Coinc_ dependencies;
    - `opam install ./coq-geocoq-axioms.opam --deps-only` to get the _GeoCoq Axioms_ dependencies;
    - `opam install ./coq-geocoq-elements.opam --deps-only` to get the _GeoCoq Elements_ dependencies;
    - `opam install ./coq-geocoq-main.opam --deps-only` to get the _GeoCoq Main_ dependencies;
    - `opam install ./coq-geocoq-algebraic.opam --deps-only` to get the _GeoCoq Algebraic_ dependencies;
    - `opam install ./coq-geocoq.opam --deps-only` to get the _GeoCoq_ dependencies.

- The general Makefile is in the top directory.
  - `make` : compilation of the Rocq scripts (after using `./configure.sh`).

- [Dune](https://dune.readthedocs.io/en/stable/rocq.html) can be used for compilation.
  - `dune build`

- You may also rely on `dune` to install just one part. Run:
  - `dune build coq-geocoq-coinc.install` to build only the _GeoCoq Coinc_ part (and its dependencies);
  - `dune build coq-geocoq-axioms.install` to build only the _GeoCoq Axioms_ part (and its dependencies);
  - `dune build coq-geocoq-elements.install` to build only the _GeoCoq Elements_ part (and its dependencies);
  - `dune build coq-geocoq-main.install` to build only the _GeoCoq Main_ part (and its dependencies);
  - `dune build coq-geocoq-algebraic.install` to build only the _GeoCoq Algebraic_ part (and its dependencies);
  - `dune build coq-geocoq.install` to build only the _GeoCoq_ part (and its dependencies).
