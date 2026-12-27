/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# Recognizing queries from a finite description

Realize a finite description of the suffix language of every query.
-/

public section

namespace FactorBound.PowerTests

/-- Equal signatures need only imply agreement on all suffixes.
Each transition reads the next column from a chosen representative.
The signature of the updated query may depend on that choice. -/
theorem recognize {k N : ℕ} {A S : Type} [Fintype S]
    (h : ℕ → A) (sign : Query → S) (size : Fintype.card S = N)
    (same : ∀ q r, sign q = sign r → ∀ v : List (Col k),
      equalAt h (v.foldl extend q) ↔ equalAt h (v.foldl extend r)) :
    ∃ (start : Fin N) (step : Fin N → Col k → Fin N) (out : Fin N → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt h (w.foldl extend initial) := by
  classical
  let e : S ≃ Fin N := Fintype.equivFinOfCardEq size
  let code (q : Query) : Fin N := e (sign q)
  let rep (i : Fin N) : Query :=
    if hit : ∃ q, code q = i then Classical.choose hit else initial
  have chosen (q : Query) : sign (rep (code q)) = sign q := by
    have hit : ∃ r, code r = code q := ⟨q, rfl⟩
    apply e.injective
    unfold rep
    rw [dite_eq_left hit]
    exact Classical.choose_spec hit
  let step (i : Fin N) (d : Col k) := code (extend (rep i) d)
  let out (i : Fin N) := decide (equalAt h (rep i))
  have run (w : List (Col k)) (q : Query) :
      out (w.foldl step (code q)) = true ↔ equalAt h (w.foldl extend q) := by
    induction w generalizing q with
    | nil =>
      change decide (equalAt h (rep (code q))) = true ↔ equalAt h q
      rw [decide_eq_true_eq]
      exact same _ _ (chosen q) []
    | cons d w ih =>
      exact (ih (extend (rep (code q)) d)).trans (same _ _ (chosen q) (d :: w))
  exact ⟨code initial, step, out, fun w => run w initial⟩

end FactorBound.PowerTests
