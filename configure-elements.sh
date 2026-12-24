#!/usr/bin/env sh
cp -f _RocqProject-Elements.in _RocqProject
find theories/Elements -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
