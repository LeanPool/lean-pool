/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ThermalShift

/-! # Energy Shell -/

@[expose] public section
namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- Positive exponential regarded as a countable nonnegative mass factor. -/
def ee (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp x)

/-- Factor an exponential tilt without a summability condition. -/
theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  simp [ee, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos x).le]

/-- Convert a whole-shell exponential tilt into independent one-site weights. -/
theorem ee_sum {I : Type*} (s : Finset I) (a : I → ℝ) :
    ee (∑ i ∈ s, a i) = ∏ i ∈ s, ee (a i) := by
  classical unfold ee;
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

/-- Normalization ratio of the wide (2T) discrete Gaussian to the true one. -/
def partitionRatio (u T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑' n, boltzmann u (2 * T) n) / (∑' n, boltzmann u T n))

/-- Comparing the physical Gibbs site at T and 2T yields an exact energy tilt,
not a continuous-Gaussian approximation. -/
theorem site_tilt (u : ℝ) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    thermalSite u T n =
      partitionRatio u T * ee (-((n : ℝ) - u) ^ 2 / (4 * T)) * thermalSite u (2 * T) n :=
  by
  have hz := partition_pos u hT
  have hz' := partition_pos u (mul_pos (by norm_num : 0 < (2 : ℝ)) hT)
  unfold thermalSite partitionRatio ee
  rw [← ENNReal.ofReal_mul (div_nonneg hz'.le hz.le), ←
    ENNReal.ofReal_mul (mul_nonneg (div_nonneg hz'.le hz.le) (Real.exp_pos _).le)]
  congr 1; field_simp [hz.ne', hz'.ne']
  unfold boltzmann; rw [← Real.exp_add]; congr 1; field_simp; ring

/-- Squared lattice distance from the physical offset over m sites (anchors included
when m=d+2). -/
def latticeEnergy {m : ℕ} (u : ℝ) (x : Fin m → ℤ) :=
  ∑ i, ((x i : ℝ) - u) ^ 2

/-- Inverting the temperature tilt on the full true product, without losing tails. -/
theorem product_tilt {m : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (x : Fin m → ℤ) :
    gibbsProduct u T x =
      partitionRatio u T ^ m * ee (-(latticeEnergy u x) / (4 * T)) *
        gibbsProduct u (2 * T) x :=
  by
  unfold gibbsProduct
  have one (i : Fin m) := site_tilt u hT (x i)
  conv_lhs => arg 2; intro i; rw [one]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 2
  rw [← ee_sum]; congr 1; unfold latticeEnergy; rw [← sum_div, ← sum_neg_distrib]

/-- Tunable exponentially small Gibbs bad-energy shell, using the exact
partition-function ratio and all integer configurations. -/
theorem shell_bound {m : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (A : ℝ) :
    (∑' x : Fin m → ℤ, if A * m ≤ latticeEnergy u x then gibbsProduct u T x else 0) ≤
      partitionRatio u T ^ m * ee (-(A * m) / (4 * T)) :=
  by
  classical
  let scale := partitionRatio u T ^ m * ee (-(A * m) / (4 * T))
  have pt (x : Fin m → ℤ) :
    (if A * m ≤ latticeEnergy u x then gibbsProduct u T x else 0) ≤
      scale * gibbsProduct u (2 * T) x :=
    by
    split
    · rename_i he
      rw [product_tilt u hT]
      apply mul_le_mul_left
      apply mul_le_mul_right
      exact
        ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg he) (by positivity)))
    · exact zero_le
  calc
    _ ≤ ∑' x : Fin m → ℤ, scale * gibbsProduct u (2 * T) x := tsum_le_tsum pt
    _ = _ := by
      rw [ENNReal.tsum_mul_left,
        show (∑' x : Fin m → ℤ, gibbsProduct u (2 * T) x) = 1 from
          rawIntegerMass_norm _ (thermalSite_norm u (mul_pos (by norm_num : 0 < (2 : ℝ)) hT))
            m,
        mul_one]
end
end C200.Physical
