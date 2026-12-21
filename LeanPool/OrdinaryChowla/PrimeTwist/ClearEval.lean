/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ClearAll
public import LeanPool.OrdinaryChowla.PrimeTwist.ChartCoordinates

/-!
# Central identities after rational clearance

After removing the lifted positive coefficients the right factor keeps
its original constant. Evaluation commutes with this replacement exactly.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {V : Finset ι} {E : Edges ι}
  {N M l : ℕ} {H U : ℝ} {z β : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

/-- Evaluation of the real polynomial obtained from the integer coefficients `D`. -/
def rightEval (N : ℕ) (D : ℕ → ℤ) (t : ℝ) := coeffEval N (fun i => (D i : ℝ)) t

theorem Cleared.eval (h : Cleared N M l U H z τ E V β)
    {x y : ι} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (hpq : (p, q) ∈ E x y)
    {D : ℕ → ℤ} (hD : LiftedFactor N M H z τ x y p q D) (t : ℝ) :
    coeffEval N (β x) (q * t) - coeffEval N (β y) (p * t) =
      coeffEval N (z x) (q * t) - coeffEval N (z y) (p * t) - rightEval N D t + D 0 := by
  have h₀ : (D 0 : ℝ) = ∑ i ∈ range (N + 1), if i = 0 then (D 0 : ℝ) else 0 := by simp
  unfold rightEval coeffEval
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, h₀, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hi₀ : i = 0
  · subst i
    simp [h.constantCoeff]
  · rw [ite_eq_right hi₀, add_zero, mul_pow, mul_pow]
    have he := h.preserved x hx y hy hpq D hD i (Nat.pos_of_ne_zero hi₀)
      (Nat.le_of_lt_succ (mem_range.mp hi))
    linear_combination t ^ i * he

end Chowla.PrimeTwist.Spectrum
