#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.33.0, without lake, then print the
# axioms of the main theorems. Defaults are the paths on conductor; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.33.0 binary
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/orchestra.6TceeNbfHyDT/lean-4.33.0-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/packages}
EXTRA=${EXTRA:-}
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
for M in E18.Defs E18.Info E18.Bsc E18.Fano E18.Cont E18.Source E18.Single E18.Tensor E18.Model E18.Protocol E18.Bridge E18.Main; do
  F=${M//.//}
  mkdir -p "build/$(dirname "$F")"
  nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  echo "$M: ok"
done
nice -n 19 "$LEAN" -j1 E18/Audit.lean
