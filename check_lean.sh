#!/usr/bin/env bash
# Check every Lean file in lean/ against a formal-conjectures checkout.
# usage: ./check_lean.sh /path/to/formal-conjectures
# The checkout should be at commit f606af160664c5a10952e9a957b100a1cd45bbeb (Lean v4.33.1),
# with dependencies fetched (`lake exe cache get`) and the Erdős #21 file built
# (`lake build FormalConjectures.ErdosProblems.«21»`).
set -euo pipefail
FC=$(cd "${1:?usage: $0 /path/to/formal-conjectures}" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$FC"
for f in "$HERE"/lean/*.lean; do
  echo "== $(basename "$f")"
  tmp=$(mktemp --suffix=.lean)
  # append axiom checks for every theorem in the file
  { cat "$f"; echo; grep -oP '^theorem \K[^ :(]+' "$f" | sed 's/^/#print axioms Erdos21./'; } > "$tmp"
  lake env lean "$tmp" 2>&1 | grep -v "^$" | sort -u
  rm -f "$tmp"
done
echo "Expected: no errors, and every theorem depends only on [propext, Classical.choice, Quot.sound]."
