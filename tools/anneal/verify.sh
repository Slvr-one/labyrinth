#!/usr/bin/env bash
# Runs inside labyrinth-anneal on a copy of the repository (`just anneal-verify` sends
# rust/src, tools/anneal and sandbox/anneal-*). 1. Anneal's own starter proof (must pass).
# 2. Probes of Labyrinth's scalar functions: each gets a placeholder proof, so the run shows
# whether Anneal's capture accepts the function and which obligation is left.
set -uo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
extra=(${ANNEAL_VERIFY_FLAGS:-})

timed() {
  local start=$SECONDS rc
  "$@"
  rc=$?
  echo "(exit $rc after $((SECONDS - start)) s)"
  return "$rc"
}

echo "=== cargo-anneal $(cargo-anneal anneal --version 2>&1 | head -1), $(uname -m)"
echo
echo "=== 1. Anneal starter proof: pub fn zero() -> u64 { 0 } returns 0"
cargo-anneal anneal init --standalone --proof-dir "$tmp/starter" >/dev/null
timed cargo-anneal anneal verify --color never "${extra[@]}" \
  --request "$tmp/starter/request.json" --receipt-out "$tmp/starter.receipt.json"
starter=$?
grep -o '"elaboration_sandbox": *"[^"]*"' "$tmp/starter.receipt.json" 2>/dev/null

sources="$(cd "$repo/rust/src" && ls *.rs | sed 's/.*/"&"/' | paste -sd, -)"
# A probe is `path` or `path@v2` (capture emits MIR Profile v2 for slices, so the spec type differs).
probe() {
  local root=${1%@v2} specs=Specs dir="$tmp/labyrinth/${1//::/_}"
  [ "$1" = "$root" ] || specs=SpecsV2
  mkdir -p "$dir"
  cat >"$dir/request.json" <<EOF
{
  "schema_version": 1,
  "compilation": {
    "source_root": "$repo/rust/src",
    "crate_root": "lib.rs",
    "crate_name": "labyrinth_core",
    "edition": "2021",
    "source_files": [$sources]
  },
  "scope": { "kind": "selected_unit", "roots": ["$root"] },
  "proof": {
    "source_root": ".",
    "sources": [
      { "module": "Spec", "path": "Spec.lean", "role": "specification" },
      { "module": "Proof", "path": "Proof.lean", "role": "proof" }
    ]
  }
}
EOF
  # The crate template from `cargo anneal init`: property True, proof left as a hole.
  printf '%s\n' module prelude 'public import Trusted.MirSemantics' '' '@[expose] public section' '' \
    'namespace Spec' '' 'open Trusted.MirAst Trusted.MirSemantics' '' "def specs : $specs where" \
    '  safety := fun _ _ => True' '  property := fun _ => True' '' 'end Spec' '' end >"$dir/Spec.lean"
  printf '%s\n' module prelude 'public import Expected' 'import Anneal.MirWp' '' 'namespace Proof' '' \
    'open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp' '' \
    'public theorem verify : Expected.claim := by' \
    '  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩' '  exact ?_' '' 'end Proof' >"$dir/Proof.lean"
  echo
  echo "=== 2. Labyrinth probe: $root (placeholder proof, so [FAIL] at the proof is expected)"
  timed cargo-anneal anneal verify --color never "${extra[@]}" --request "$dir/request.json"
}

for root in ${ANNEAL_PROBES:-polar::normalize polar::angle_delta walker::interpolate tree::reaches@v2 tree::set_parent}; do
  probe "$root"
done

for example in "$repo"/sandbox/anneal-*/request.json; do
  [ -f "$example" ] || continue
  echo
  echo "=== 3. Sandbox example: $(dirname "${example#"$repo/"}")"
  timed cargo-anneal anneal verify --color never "${extra[@]}" --request "$example"
  [ $? -eq 0 ] || starter=1
done

echo
if [ "$starter" -eq 0 ]; then
  echo "anneal-verify: the starter proof (and any sandbox example) verified"
else
  echo "anneal-verify: a proof that must pass did not verify; see above"
fi
exit "$starter"
