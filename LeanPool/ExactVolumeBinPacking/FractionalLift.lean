/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.TripleLift
public import LeanPool.ExactVolumeBinPacking.FractionalMatching
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-!
# Fractional Lift
-/

@[expose] public section

namespace TripleLift.Witness

variable {α : Type*} {B : ℕ} (w : Witness α B)

/-- The target has a fractional perfect matching supported on zero-score triples.
The same score sums to zero over all target labels. -/
theorem fractional [Fintype α] [DecidableEq w.Target] (K : ℚ) :
    (∑ x : w.Target, (w.score K x : ℝ)) = 0 ∧
    ∃ weight : Finset w.Target → ℝ,
      (∀ T, 0 ≤ weight T) ∧
      (∀ T, 0 < weight T → T.card = 3 ∧ ∑ x ∈ T, (w.score K x : ℝ) = 0) ∧
      ∀ x : w.Target, ∑ T ∈ Finset.univ.filter (fun T => x ∈ T), weight T = 1 := by
  classical
  obtain ⟨hdis, hzero, hdeg, _⟩ := w.cover K
  let triple : w.Edge → Finset w.Target := fun e => {w.left e, w.right e, w.job e}
  have hcard (e : w.Edge) : (triple e).card = 3 := by
    obtain ⟨h₁, h₂, h₃⟩ := hdis e
    simp [triple, h₁, h₂, h₃]
  have htriple (e : w.Edge) : ∑ x ∈ triple e, (w.score K x : ℝ) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hdis e
    simpa [triple, h₁, h₂, h₃, add_assoc] using (show
      ((w.score K (w.left e) + w.score K (w.right e) + w.score K (w.job e) : ℚ) : ℝ) = 0
        from by exact_mod_cast hzero e)
  have htwice (x : w.Target) : (Finset.univ.filter (fun e => x ∈ triple e)).card = 2 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have he : {e : w.Edge // x ∈ triple e} ≃
        {e : w.Edge // w.left e = x ∨ w.right e = x ∨ w.job e = x} :=
      Equiv.subtypeEquivRight (by intro e; simp [triple, eq_comm])
    exact (Nat.card_congr he).trans (hdeg x)
  exact FractionalMatching.half_matching (fun x => (w.score K x : ℝ))
    triple hcard htriple htwice


end TripleLift.Witness
