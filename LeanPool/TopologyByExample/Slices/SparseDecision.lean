/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.SparseBounds
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Classification from sparse witness and candidate families

The algorithm searches two finite families. A witness identifies a realised row;
a refutation excludes a row from the candidate cover. An unresolved result only
means that the supplied candidate has no witness in the supplied family, not that
its realisability is an open question in the literature.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.

## Replaying the connectedness, separation and covering certificates

The pinned upstream generator produces the unsplit certificate files. The input
commit below records the 26 upstream files in pool paths after import normalization
and removal of the upstream diagnostics and option overrides. The output commit
contains the partitioned certificates checked by the pool.

Run the replay in a checkout containing the import. The patch applies to the input snapshot
and the comparisons detect drift from the committed pool sources.

```bash
set -euo pipefail

input=94ff1ca9516a3dd1243686aca387c7a76a5ce3c1
output=2b47ccbb32b11411aa923ea376645e6d6325289d
theory=LeanPool/TopologyByExample/Generated/StudyTheory
study=LeanPool/TopologyByExample/Slices/ConnectednessSeparationCovering

if ! git cat-file -e "$input^{commit}" 2>/dev/null ||
    ! git cat-file -e "$output^{commit}" 2>/dev/null; then
  git fetch https://github.com/LeanPool/lean-pool.git refs/pull/1278/head
fi

replay="$(mktemp -d "${TMPDIR:?}/topology-certificates.XXXXXXXX")"
mkdir "$replay/applied" "$replay/expected"
git archive "$input" -- "$theory.lean" "$study" | tar -x -C "$replay/applied"
git diff --binary --full-index "$input" "$output" -- "$theory.lean" "$theory" "$study" \
  > "$replay/port.patch"

git -C "$replay/applied" init -q
git -C "$replay/applied" add -- LeanPool
git -C "$replay/applied" apply --check --index "$replay/port.patch"
git -C "$replay/applied" apply --index "$replay/port.patch"
git archive "$output" -- "$theory.lean" "$theory" "$study" | tar -x -C "$replay/expected"
diff -r "$replay/expected/LeanPool" "$replay/applied/LeanPool"
git diff --exit-code "$output" HEAD -- "$theory.lean" "$theory" "$study"

printf 'Certificate replay and committed-source drift checks passed in %s\n' "$replay"
```

The [import PR](https://github.com/LeanPool/lean-pool/pull/1278) records the upstream
generation command and the partitioning steps.
-/

@[expose] public section
namespace TopologyByExample.Slices.Sparse

/-- A verified witness, an unclassified candidate, or a refuted row. -/
inductive Outcome (m k : Nat) where
  /-- An index in the supplied witness family. -/
  | witness (i : Fin m)
  /-- An index in the candidate family, without a listed witness. -/
  | unresolved (i : Fin k)
  /-- A row outside the candidate cover. -/
  | refuted
  deriving DecidableEq

/-- Search only the witness and candidate families, not the full Boolean cube. -/
def classify {n m k : Nat} (w : Fin m → Row n) (c : Fin k → Row n) (r : Row n) : Outcome m k :=
  match Fin.find? (fun i ↦ decide (w i = r)) with
  | some i => .witness i
  | none => match Fin.find? (fun i ↦ decide (c i = r)) with
    | some i => .unresolved i
    | none => .refuted

/-- Meaning of the classification, relative to a set of realised rows. -/
def Outcome.Correct {n m k : Nat} (S : Set (Row n)) (w : Fin m → Row n)
    (c : Fin k → Row n) (r : Row n) : Outcome m k → Prop
  | .witness i => w i = r ∧ r ∈ S
  | .unresolved i => c i = r ∧ ¬ ∃ j, w j = r
  | .refuted => r ∉ S

/-- Valid witnesses and a candidate cover make every classification sound. -/
theorem classify_correct {n m k : Nat} (S : Set (Row n)) (w : Fin m → Row n)
    (c : Fin k → Row n) (hw : ∀ i, w i ∈ S) (hc : ∀ r ∈ S, ∃ i, r = c i) (r : Row n) :
    Outcome.Correct S w c r (classify w c r) := by
  by_cases h : ∃ i, w i = r
  · simp only [classify, Fin.find?_eq_dite, decide_eq_true_eq, h, dite_true]
    exact ⟨Fin.find_spec h, (Fin.find_spec h) ▸ hw _⟩
  · by_cases h' : ∃ i, c i = r
    · simp only [classify, Fin.find?_eq_dite, decide_eq_true_eq, h, h', dite_false, dite_true]
      exact ⟨Fin.find_spec h', h⟩
    · simp only [classify, Fin.find?_eq_dite, decide_eq_true_eq, h, h', dite_false]
      intro hr
      obtain ⟨i, hi⟩ := hc r hr
      exact h' ⟨i, hi.symm⟩

example : classify (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ false)
    (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ false) (fun _ ↦ false) = .witness 0 := by decide +kernel
example : classify (fun i : Fin 0 ↦ Fin.elim0 i)
    (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ false) (fun _ ↦ false) = .unresolved 0 := by decide +kernel
example : classify (fun i : Fin 0 ↦ Fin.elim0 i)
    (fun i : Fin 0 ↦ Fin.elim0 i) (fun _ : Fin 2 ↦ false) = .refuted := by decide +kernel

end TopologyByExample.Slices.Sparse
