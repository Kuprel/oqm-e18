#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake.
# Then print the axioms of the main theorems and replay every module in the kernel (leanchecker).
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
# All modules, in dependency order.
MODS="E18.Defs E18.Finite E18.Info E18.Bsc E18.Fano E18.Cont E18.Source E18.Single E18.Tensor
  E18.Model E18.Protocol E18.Bridge E18.Intrinsic E18.IntrinsicGen E18.Reduce E18.Weak
  E18.FormFin E18.FormReduce E18.FormBound E18.FormCont E18.FormSuper E18.FormExists E18.Form
  E18.Main Challenge Solution"
# Challenge.lean states the three theorems with `sorry` on purpose, so its warnings
# ("declaration uses `sorry`") are not errors. Every other module must have no warning.
for M in $MODS; do
  F=${M//.//}
  WAE=true; [ "$M" = Challenge ] && WAE=false
  mkdir -p "build/$(dirname "$F")"
  nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=$WAE \
    -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  echo "$M: ok"
done
nice -n 19 "$LEAN" -j1 E18/Audit.lean
# Replay each module in the kernel, one module per run. leanchecker looks for a program named lean
# on the PATH.
for M in $MODS; do
  PATH=$(dirname "$LEAN"):$PATH nice -n 19 "$(dirname "$LEAN")/leanchecker" "$M"
done
echo "leanchecker: ok"
