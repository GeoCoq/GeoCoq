#!/usr/bin/env sh
cp -f _RocqProject.in _RocqProject
find theories -name "*.v" >> _RocqProject
coq_makefile -f _RocqProject -o Makefile
rm -f .coqdeps.d
