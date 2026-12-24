#!/usr/bin/env sh
cp -f _RocqProject-Coinc.in _RocqProject
find theories/Coinc -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
