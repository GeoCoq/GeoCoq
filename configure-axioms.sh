#!/usr/bin/env sh
cp -f _RocqProject-Axioms.in _RocqProject
find theories/Axioms -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
