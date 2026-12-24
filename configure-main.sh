#!/usr/bin/env sh
cp -f _RocqProject-Main.in _RocqProject
find theories/Main -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
