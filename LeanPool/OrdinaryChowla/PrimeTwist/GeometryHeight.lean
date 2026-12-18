/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.LiftedGraph

/-!
# Choosing one height exponent for real coordinates

A single exponent controls every positive coefficient after clearance.
The exponent depends on the degree and the input polynomial growth,
independently of the lift level and the vertex constants.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N a M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {D h U H Y Q : ℝ}

/-- A common polynomial exponent for the real chart correction. -/
def geometryHeight (N a : ℕ) := 3 * a + 2 + 3 * N

theorem loop_residue_height (hY : 2 ≤ Y) (hH : 0 ≤ H)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hh : H ≤ Y ^ a) :
    residueBound l U H ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 1 ≤ Y := by linarith
  have hp : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have h₂ : 2 ≤ Y ^ 2 := by nlinarith
  calc
    _ ≤ (Y ^ 2 * Y ^ a * Y ^ a) * Y ^ a := by
      unfold residueBound
      gcongr
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

theorem point_height (hY : 2 ≤ Y) (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2 * Y) {j : ℕ} (hj : j ≤ N) :
    |(h * x) ^ j| ≤ Y ^ (3 * N) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 ≤ Y := by linarith
  have h₁ : h * x ≤ Y ^ 3 := by
    exact (mul_le_mul hh₂ hx₂ hx₁ hY₀).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg Y)])
  rw [abs_of_nonneg (by positivity : 0 ≤ (h * x) ^ j), pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ j).trans
    (pow_le_pow_right₀ (one_le_pow₀ hY₁) hj)

theorem bracket_height (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a)
    (hW : ∀ t, |W t| ≤ Y ^ a) {v : α → ℝ} (hv : ∀ t, |v t| ≤ Y ^ a) :
    |B.apply W v| ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 0 < Y := by linarith
  have hD₀ := hB.nonneg
  refine (hB.eval (by positivity) hW hv).trans ?_
  calc
    _ ≤ Y ^ 2 * Y ^ a * (Y ^ a) ^ 2 := by gcongr
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem LoopBudget.height (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hH : H ≤ Y ^ a)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a) (hW : ∀ t, |W t| ≤ Y ^ a)
    (hv : ∀ i ∈ V, ∀ j ∈ range (N + 1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a) :
    ClearanceHeight B W N (geometryHeight N a) l h Y U H X v V := by
  intro i hi j hj hj₀
  have hY₀ := hp.ypos
  have hx := point_height hY hh₁ hh₂ (hp.xpos i).le (hp.scale i).2
    (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz := loop_residue_height hY hb.scale hl hu hH
  have hv' := bracket_height hY hr hB hD hW (hv i hi j hj hj₀)
  rw [geometryHeight, pow_add, abs_mul]
  exact ⟨mul_le_mul hz hx (abs_nonneg _) (by positivity),
    mul_le_mul hv' hx (abs_nonneg _) (by positivity)⟩

end Chowla.PrimeTwist.Spectrum
