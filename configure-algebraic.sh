#!/usr/bin/env sh
cp -f _RocqProject-Algebraic.in _RocqProject
find theories/Algebraic -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
