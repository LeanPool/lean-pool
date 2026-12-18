/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Dynamics.VerticalDecompositionBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeCentralSeed
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestVerticalBounds
public import LeanPool.OrdinaryChowla.Vertical.Summand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Top-layer frequency extraction preserving every existing equivariance -/

@[expose] public section
noncomputable section

/-! ## Quantitative top-layer selection with a prescribed transformation law -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

theorem top_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
    p + 1 + verticalDecompositionBudget (p + 1) ≤ (p + C) ^ C := by
  obtain ⟨a, _, ha⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨C, hC, hcost⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + (Polynomial.X + 1 + Polynomial.C a) ^ a)
  refine ⟨C, hC, fun p hp => ?_⟩
  exact (add_le_add le_rfl (ha (p + 1) (by linarith))).trans
    (by simpa [Polynomial.eval₂_pow] using hcost p hp)

theorem half_inv_budget (p : ℝ) :
    (Real.exp (-p) / 2)⁻¹ ≤ Real.exp (p + 1) := by
  rw [inv_div, Real.exp_neg, div_inv_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

theorem select_top {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : p + 1 + q ≤ r)
    (S : Finset (Unit → ℤ)) (hs : S.Nonempty) (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖)
    {J : Type*} [Fintype J] (η : J → L →ₗ[ℚ] ℚ) (V : J → D.Niltest (fun _ : Unit => 1))
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (hh : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ q)
    (hV : ∀ j, (V j).ComplexityLE (p + 1) ∧ (V j).orbit = T.orbit)
    (hη : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) =
        character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) *
          (V j).observable x)
    (hz : ∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
      ∀ j x, (V j).observable (z • x) = c * (V j).observable x)
    (herr : ∀ x, ‖(∑ j, (V j).eval x) - T.eval x‖ ≤ Real.exp (-p) / 2) :
    ∃ (U : D.Niltest (fun _ : Unit => 1)) (ξ : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE r ∧
      (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ r) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
        ∀ x, U.observable (z • x) = c * U.observable x) ∧
      Real.exp (-r) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨j, hj⟩ := biased_summand hs T.eval (fun j => (V j).eval) (Real.exp_pos (-p))
    (Real.exp_pos q) hcard (fun x _ => herr x) hbias
  refine ⟨V j, η j, (hV j).2, (hV j).1.mono (by linarith),
    (fun i => (hh j i).trans (show q ≤ _ by linarith)), hη j, fun z c h => hz z c h j, ?_⟩
  refine le_trans ?_ hj
  rw [le_div_iff₀ (by positivity)]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-r) * (Real.exp 1 * Real.exp q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

end Chowla.Vertical

end

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

/-- A biased test on any nonempty finite set of integers admits a biased
top-layer component with the same orbit. Every existing transformation
law, in particular the character on a designated central line, survives. -/
theorem top_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
      Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
      ∃ (U : D.Niltest (fun _ : Unit => 1)) (η : L →ₗ[ℚ] ℚ),
        U.orbit = T.orbit ∧ U.ComplexityLE ((p + C) ^ C) ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
          ∀ x, U.observable (z • x) = c * U.observable x) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨C, hC, hcost⟩ := top_budget
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d _ _ _ _ D T p hp ht S hs hbias
  obtain ⟨J, inst, η, V, hcard, hh, hV, hη, _, hz, _, herr⟩ :=
    T.exists_controlled_vertical_decomposition (by linarith : 0 ≤ p + 1)
      (ht.mono (by linarith)) (Real.exp (-p) / 2) (by positivity) (half_inv_budget p)
  exact select_top D T hp (verticalDecompositionBudget_nonneg (by linarith : 0 ≤ p + 1))
    (hcost p hp) S hs hbias η V hcard hh hV hη hz herr

end Chowla.Vertical
