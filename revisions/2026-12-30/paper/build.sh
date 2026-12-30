#!/bin/sh
set -eu
umask 077
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798635240 FORCE_SOURCE_DATE=1 TZ=UTC
export TEXMFVAR=./texvar TEXMFCONFIG=./texconfig TEXINPUTS=.:./texdeps//: TMPDIR="$PWD"
if [ -d pk ]; then export PKFONTS=./pk//:; fi
export MKTEXPK=0 MKTEXTFM=0 openout_any=p
for i in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -recorder main.tex > "pass$i.log" || { tail -30 "pass$i.log"; exit 1; }
done
if grep -Ei 'Warning:|Overfull|Underfull|Missing character|^!|undefined references|multiply defined' main.log; then exit 1; fi
sha256sum main.pdf main.tex
