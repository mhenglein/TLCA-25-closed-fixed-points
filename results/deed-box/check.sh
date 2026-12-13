#!/bin/sh
set -eu
cd "$(dirname "$0")/../../formal"
lake build FrontierResearch.DeedBox.Controls FrontierResearch.DeedBox.Collision
for mod in Basic Escape Controls Collision; do
  lake env leanchecker "FrontierResearch.DeedBox.$mod"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import FrontierResearch.DeedBox.Controls'
  echo 'import FrontierResearch.DeedBox.Collision'
  awk '/^(theorem|def) /{print "#print axioms FrontierResearch.DeedBox."$2}' FrontierResearch/DeedBox/Basic.lean FrontierResearch/DeedBox/Escape.lean FrontierResearch/DeedBox/Controls.lean
  awk '/^(theorem|def|structure) /{print "#print axioms FrontierResearch.DeedBox.Collision."$2}' FrontierResearch/DeedBox/Collision.lean
} > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" > "$tmp/output"
cat "$tmp/output"
ordinary=".* (does not depend on any axioms|depends on axioms: [[](propext|Quot[.]sound|propext, Quot[.]sound)[]])"
classical="'FrontierResearch[.]DeedBox[.]Collision[.](retain|allSeeds|missed|finiteBatch|obstruction|constantControl)' depends on axioms: [[]propext, Classical[.]choice, Quot[.]sound[]]"
if grep -Ev "^($ordinary|$classical)$" "$tmp/output"; then exit 1; fi
test "$(grep -c '^#print' "$tmp/Audit.lean")" = "$(wc -l < "$tmp/output" | tr -d ' ')"
