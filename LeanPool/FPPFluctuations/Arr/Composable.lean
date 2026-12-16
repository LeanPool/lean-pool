/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import Mathlib.Algebra.BigOperators.Fin

/-! # Iterated composition of the limit fields -/

public section

open scoped BigOperators

namespace FPPFluctuations.Arr

/-- Iterating (comp) along a partition `t₀ < t₁ < ⋯ < t_{n+1}` (used by `negative` l.307 and
`ratio` l.332). -/
theorem IsComposable.iter {ζ : FieldArray} (hζ : IsComposable ζ) (n : ℕ) (t : Fin (n + 2) → ℚ)
    (ht : StrictMono t) (x y : ℝ) :
    (∀ z : Fin (n + 2) → ℝ, z 0 = x → z (Fin.last (n + 1)) = y →
      ζ (pair (t 0) (t (Fin.last (n + 1))) (ht (Fin.last_pos))) (x, y) ≤
        ∑ i : Fin (n + 1), ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))
          (z i.castSucc, z i.succ)) ∧
    ∃ z : Fin (n + 2) → ℝ, z 0 = x ∧ z (Fin.last (n + 1)) = y ∧
      ζ (pair (t 0) (t (Fin.last (n + 1))) (ht (Fin.last_pos))) (x, y) =
        ∑ i : Fin (n + 1), ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))
          (z i.castSucc, z i.succ) := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro z hz₀ hz₁
      rw [Fin.sum_univ_one]
      change _ ≤ ζ (pair (t 0) (t (Fin.last 1)) (ht Fin.last_pos)) (z 0, z (Fin.last 1))
      rw [hz₀, hz₁]
    · refine ⟨Fin.cons x (fun _ => y), rfl, rfl, ?_⟩
      rw [Fin.sum_univ_one]
      rfl
  | succ n ih =>
    let t' : Fin (n + 2) → ℚ := fun i => t i.succ
    have ht' : StrictMono t' := fun _ _ h => ht (Fin.succ_lt_succ_iff.mpr h)
    let p : TimePair := pair (t 0) (t' 0) (ht (Fin.castSucc_lt_succ (i := (0 : Fin (n + 2)))))
    let q : TimePair := pair (t' 0) (t' (Fin.last (n + 1))) (ht' Fin.last_pos)
    have hsplit := hζ p q rfl x y
    constructor
    · intro z hz₀ hzlast
      let z' : Fin (n + 2) → ℝ := fun i => z i.succ
      have htail := (ih t' ht' (z' 0) y).1 z' rfl hzlast
      rw [Fin.sum_univ_succ]
      calc
        _ ≤ ζ p (x, z' 0) + ζ q (z' 0, y) := hsplit.1 _
        _ ≤ _ := by
          change _ ≤ ζ p (z 0, z' 0) +
            ∑ i : Fin (n + 1), ζ (pair (t' i.castSucc) (t' i.succ) (ht' i.castSucc_lt_succ))
              (z' i.castSucc, z' i.succ)
          rw [hz₀]
          exact add_le_add_right htail _
    · obtain ⟨a, ha⟩ := hsplit.2
      obtain ⟨z', hz'₀, hz'last, htail⟩ := (ih t' ht' a y).2
      refine ⟨Fin.cons x z', rfl, hz'last, ?_⟩
      rw [Fin.sum_univ_succ]
      calc
        _ = ζ p (x, a) + ζ q (a, y) := ha
        _ = _ := by
          rw [htail]
          simp only [Fin.cons_succ, hz'₀]
          rfl

end FPPFluctuations.Arr
