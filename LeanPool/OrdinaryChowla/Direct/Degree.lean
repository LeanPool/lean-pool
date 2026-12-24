/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Product
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestComplement

/-! # Putting products of different degrees under one detector -/

@[expose] public section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Direct.NativeWord

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem raiseStep {s t : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u)
    (hst : s ≤ t) : NativeWord t (raisedNiltestBudget p) u := by
  obtain ⟨d, D, T, hT, hb, rfl⟩ := hu
  let E : Geometry t d := { L := D.L, model := D.model.raiseStep hst }
  have hp := (Nat.cast_nonneg d).trans hT.1.1
  exact ⟨d, E, T.raiseStep hst, T.raiseStep_complexity hst hp hT, hb,
    funext fun x => T.raiseStep_eval hst (fun _ => x)⟩

theorem exists_mixed_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ,
      (∀ i, ∃ d ≤ s, NativeWord d p (u i)) →
      NativeWord s ((p + C) ^ C) (fun x => ∏ i, u i x) := by
  obtain ⟨c, _, hprod⟩ := exists_prod
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 2) ^ 2 + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro ι _ s p hι u hu
  have hp := (Nat.cast_nonneg _).trans hι
  have h (i : ι) : NativeWord s (raisedNiltestBudget p) (u i) := by
    obtain ⟨d, hd, hi⟩ := hu i
    exact hi.raiseStep hd
  refine (hprod (hι.trans (le_raisedNiltestBudget p)) u h).mono ?_
  simpa [Q, X, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp

end Chowla.Direct.NativeWord
