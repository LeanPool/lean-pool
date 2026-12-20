/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import LeanPool.TwoHarmonicPrice.NativeCommonCellReadback

/-! Coefficient identities after changing the hidden period to one. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector.Common
open StationaryExp SpeedChange.OneSided

open scoped ContDiff

variable {ι : Type*} (i : ι) (σ : ι → Fin 2 → CellVector) {L m e : ℝ} (hL : 0 < L)
  (hm : 0 < m) (he : 0 < e) (hs : σ i = diffusion L m e)

include hm he hs in
theorem rescaled_block : Cells.blockA σ i = !![m + e, m / L; m / L, m / L ^ 2] := by
  ext u v
  have a : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases u <;> fin_cases v <;> simp [Cells.blockA, hs, diffusion, Fin.sum_univ_two] <;>
        ring_nf <;>
      simp [a, Real.sq_sqrt hm.le, Real.sq_sqrt he.le] <;>
    ring

include hL hm he hs in
theorem rescaled_posDef : (Cells.blockA σ i).PosDef := by
  rw [rescaled_block i σ hm he hs]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [Matrix.conjTranspose]
  · intro x hx
    have hq : 0 < e * (x 0) ^ 2 + m * (x 0 + x 1 / L) ^ 2 := by
      by_cases h : x 0 = 0
      · have ht : x 1 ≠ 0 := by
          intro g
          exact hx (by ext j; fin_cases j <;> simp [h, g])
        simpa [h] using mul_pos hm (sq_pos_of_ne_zero (div_ne_zero ht hL.ne'))
      exact
        add_pos_of_pos_of_nonneg (mul_pos he (sq_pos_of_ne_zero h))
          (mul_nonneg hm.le (sq_nonneg _))
    rw [star_trivial]
    convert hq using 1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

include hL hm he hs in
theorem rescaled_cost (b : ℝ) : fluxCost (Cells.blockA σ i) (drift L b) = b ^ 2 / m := by
  have hw : (Cells.blockA σ i).mulVec ![0, b * L / m] = drift L b := by
    rw [rescaled_block i σ hm he hs]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, drift] <;>
      field_simp [hm.ne', hL.ne']
  rw [fluxCost, inv_mulVec_eq_of_solution (rescaled_posDef i σ hL hm he hs) hw]
  simp [dotProduct, Fin.sum_univ_two, drift]
  field_simp [hm.ne', hL.ne']

variable (P : ℝ) [hP : Fact (0 < P)] (d : AddCircle P →ᵇ ℝ)
theorem density_smooth {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hd : ∀ x : ℝ, d (x : AddCircle P) = ρ x) :
    ContDiff ℝ ∞ (fun y => density P d (quotient y)) := by
  change ContDiff ℝ ∞ (fun y : CellVector => d (scale P (y 1 : SelectorCircle)))
  simp only [scale, AddCircle.equivAddCircle_apply_mk, hd, inv_one, one_mul]
  exact
    hρ.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.mul
        contDiff_const)

end C201.AppendixB.Selector.Common
