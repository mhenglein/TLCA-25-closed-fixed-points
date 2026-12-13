#!/bin/sh
set -eu
cd "$(dirname "$0")/../../formal"
lake build FrontierResearch.DeedBox.Controls
for mod in Basic Escape Controls; do
  lake env leanchecker "FrontierResearch.DeedBox.$mod"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import FrontierResearch.DeedBox.Controls'
  awk '/^(theorem|def) /{print "#print axioms FrontierResearch.DeedBox."$2}' FrontierResearch/DeedBox/*.lean
} > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" > "$tmp/output"
cat "$tmp/output"
if grep -Ev "^(.* does not depend on any axioms|.* depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\])$" "$tmp/output"; then exit 1; fi
test "$(grep -c '^#print' "$tmp/Audit.lean")" = "$(wc -l < "$tmp/output" | tr -d ' ')"
