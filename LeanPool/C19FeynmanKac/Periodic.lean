/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Uniformization
public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveEquations

/-! # The finite periodic C19 killed walk -/

@[expose] public section

open Matrix LeanDirac
open scoped Matrix.Norms.Operator

namespace C19FeynmanKac

noncomputable section

/-- Sites of the finite periodic C19 cube. -/
abbrev Site (L : ℕ) := PeriodicCubicSite L

/-- The leading rest-phase-removed kinetic operator has bond rates w/χ₀. -/
def jumpRate (d : C19Neighbor) : ℝ := c19Weight d / chi0

theorem jumpRate_nonneg (d : C19Neighbor) : 0 ≤ jumpRate d := by
  unfold jumpRate c19Weight chi0
  split <;> norm_num

theorem totalJumpRate : ∑ d : C19Neighbor, jumpRate d = 24 / 19 := by
  simp_rw [jumpRate, div_eq_mul_inv]
  rw [← Finset.sum_mul, C19Core.CoarseGraining.weights_sum]
  norm_num [chi0]

variable (L : ℕ) [NeZero L]

/-- Coincident periodic destinations are summed, including self-jumps on
degenerate period-one tori. -/
def jumps : Matrix (Site L) (Site L) ℝ :=
  fun x y => ∑ d : C19Neighbor,
    if periodicC19Neighbor L x d = y then jumpRate d else 0

omit [NeZero L] in
theorem jumps_nonneg (x y : Site L) : 0 ≤ jumps L x y := by
  exact Finset.sum_nonneg fun d _ => by split <;> simp [jumpRate_nonneg]

theorem jumps_row_sum (x : Site L) : ∑ y, jumps L x y = 24 / 19 := by
  unfold jumps
  rw [Finset.sum_comm]
  simpa [Finset.sum_ite_eq, eq_comm] using totalJumpRate

/-- Imaginary-time generator with an externally declared scalar potential. -/
def generator (V : Site L → ℝ) : Matrix (Site L) (Site L) ℝ :=
  jumps L - Matrix.diagonal (fun x => 24 / 19 + V x)

theorem generator_apply (V f : Site L → ℝ) (x : Site L) :
    (generator L V *ᵥ f) x =
      (∑ d : C19Neighbor, jumpRate d * (f (periodicC19Neighbor L x d) - f x)) - V x * f x := by
  classical
  unfold generator
  rw [Matrix.sub_mulVec]
  change (jumps L *ᵥ f) x - (Matrix.diagonal (fun x => 24 / 19 + V x) *ᵥ f) x = _
  rw [Matrix.mulVec_diagonal]
  have hj : (jumps L *ᵥ f) x = ∑ d : C19Neighbor, jumpRate d * f (periodicC19Neighbor L x d) := by
    unfold Matrix.mulVec dotProduct jumps
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp [eq_comm]
  rw [hj]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, totalJumpRate]
  ring

/-- One Poisson trial, with its missing row mass representing killing. -/
def transition (V : Site L → ℝ) (rate : ℝ) : Matrix (Site L) (Site L) ℝ :=
  rate⁻¹ • jumps L + Matrix.diagonal (fun x => 1 - (24 / 19 + V x) / rate)

omit [NeZero L] in
theorem transition_nonneg (V : Site L → ℝ) {rate : ℝ} (hrate : 0 < rate)
    (hV : ∀ x, 24 / 19 + V x ≤ rate) (x y : Site L) :
    0 ≤ transition L V rate x y := by
  unfold transition
  change 0 ≤ rate⁻¹ * jumps L x y +
    Matrix.diagonal (fun x => 1 - (24 / 19 + V x) / rate) x y
  apply add_nonneg (mul_nonneg (inv_nonneg.mpr hrate.le) (jumps_nonneg L x y))
  by_cases h : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq]
    exact sub_nonneg.mpr ((div_le_iff₀ hrate).2 (by simpa using hV x))
  · rw [Matrix.diagonal_apply_ne _ h]

/-- The only missing probability in a row is V(x)/rate. When V is zero the
matrix is a genuine Markov transition. -/
theorem transition_row_sum (V : Site L → ℝ) {rate : ℝ} (x : Site L) :
    ∑ y, transition L V rate x y = 1 - V x / rate := by
  classical
  unfold transition
  change (∑ y, (rate⁻¹ * jumps L x y +
    Matrix.diagonal (fun i => 1 - (24 / 19 + V i) / rate) x y)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, jumps_row_sum]
  simp only [Matrix.diagonal_apply, Fintype.sum_ite_eq]
  ring

omit [NeZero L] in
theorem generator_eq_uniformized (V : Site L → ℝ) {rate : ℝ} (hrate : rate ≠ 0) :
    generator L V = rate • (transition L V rate - 1) := by
  classical
  ext x y
  unfold generator transition
  by_cases h : x = y
  · subst y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    field_simp
    ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, sub_zero, add_zero]
    field_simp

/-- Finite periodic Feynman–Kac in the equivalent uniformized killing form.
Every matrix power gives the total weight of paths of that trial length. -/
theorem periodic_feynman_kac (V : Site L → ℝ) {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • generator L V) =
      ∑' n : ℕ, poissonWeight (t * rate) n • (transition L V rate) ^ n := by
  rw [generator_eq_uniformized L V hrate, smul_smul]
  exact poisson_uniformization _ _

end
end C19FeynmanKac
