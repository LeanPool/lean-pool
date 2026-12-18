/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Bracket

/-!
# The central equation in corrected coordinates

The alternating group law is expanded exactly. All remaining
nonconstant errors consist of three bilinear terms in bounded vectors
and the central coordinate of the left error.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W x y c e : α → ℝ} {K D u Δ z w g b : ℝ}

/-- Horizontal residual in a chart. -/
def chartResidual (W : α → ℝ) (u : ℝ) (x : α → ℝ) := x - u • W

/-- Central coordinate after left translation by the negative residual. -/
def corrected (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :=
  z + u * B.apply W x

omit [Fintype α] in
theorem chartResidual_add (W : α → ℝ) (u : ℝ) (x : α → ℝ) :
    chartResidual W u x + u • W = x := sub_add_cancel _ _

theorem corrected_eq (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :
    corrected B W u x z = z - B.apply (chartResidual W u x) (u • W) := by
  have hh : B.apply (chartResidual W u x) W = B.apply x W := by
    have hl := B.add_left (chartResidual W u x) (u • W) W
    rw [chartResidual_add, B.smul_left, B.self, mul_zero, add_zero] at hl
    exact hl.symm
  rw [corrected, B.smul_right, hh, B.flip x W]
  ring

theorem corrected_relation (hxy : x = e + y + c)
    (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (W : α → ℝ) (u Δ : ℝ) :
    let v := chartResidual W Δ c
    let r := chartResidual W (u - Δ) y
    corrected B W u x z - corrected B W (u - Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v := by
  let v := chartResidual W Δ c
  let r := chartResidual W (u - Δ) y
  have hy : y = r + (u - Δ) • W := (chartResidual_add W (u - Δ) y).symm
  have hc : c = v + Δ • W := (chartResidual_add W Δ c).symm
  change corrected B W u x z - corrected B W (u - Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v
  rw [corrected, corrected, B.row_eval, hxy, hy, hc]
  rw [hy, hc] at hz
  simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, B.self] at hz ⊢
  rw [B.flip e W, B.flip r W] at hz
  linear_combination hz

/-- Allowance for the original error and the quadratic bracket correction. -/
def driftError (r : ℕ) (D K : ℝ) := K + 3 * ((r : ℝ) ^ 2 * D * K ^ 2)

theorem corrected_bound (hB : B.Bounded D) (hK : 0 ≤ K)
    (hxy : x = e + y + c) (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (he : ∀ t, |e t| ≤ K) (hg : |g| ≤ K)
    (hy : ∀ t, |chartResidual W (u - Δ) y t| ≤ K)
    (hc : ∀ t, |chartResidual W Δ c t| ≤ K) :
    |corrected B W u x z - corrected B W (u - Δ) y w -
      (b - Δ * B.apply W (chartResidual W Δ c)) -
      (∑ t, B.row W t * chartResidual W Δ c t) * u| ≤ driftError (Fintype.card α) D K := by
  rw [corrected_relation hxy hz W u Δ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (hB.eval hK hy hc)).trans ?_
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hg (hB.eval hK he hy)))
    (hB.eval hK he hc)) le_rfl).trans ?_
  unfold driftError
  exact le_of_eq (by ring)

end Chowla.PrimeTwist.Spectrum
