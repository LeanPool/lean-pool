/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzcGridTransfer
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ8PoissonMoments

/-! Certified overflow probability for the actual finite Poisson experiment,
using its count variance, including the floor of the last data-frame index. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
theorem count_variance (r : ℝ≥0) :
    (∫⁻ j:ℕ,ENNReal.ofReal (((j:ℝ)-(r:ℝ))^2) ∂poissonMeasure r)=(r:ℝ≥0∞) := by
  have moment : Eval r (fun j => ((j:ℝ)-r)^2) (r:ℝ) := by
    convert quartic r ((r:ℝ)^2) (-2*(r:ℝ)) 1 0 0 using 1
    · funext j;ring
    · ring
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  calc
    _=∑' j:ℕ, ENNReal.ofReal (pm r j * ((j:ℝ)-(r:ℝ))^2) := by
      congr 1;funext j;rw [ENNReal.ofReal_mul (pm_nonneg r j),mul_comm];rfl
    _=ENNReal.ofReal (r:ℝ) := by rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg
        (pm_nonneg r j) (sq_nonneg _)) moment.summable,moment.tsum_eq]
    _=_ := by simp
theorem overflow_cost (r : ℝ≥0) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (gap : (r : ℝ) + d ≤ n + 1) :
    ENNReal.ofReal (d ^ 2) * poissonMeasure r (Ioi n) ≤ (r : ℝ≥0∞) := by
  rw [← count_variance, ← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral (Ioi n) _)
  apply setLIntegral_mono' measurableSet_Ioi; intro j hj
  have l : (n : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
  exact
    ENNReal.ofReal_le_ofReal
      (by
        nlinarith [sq_nonneg ((j : ℝ) - (r : ℝ) - d),
          mul_nonneg hd (show 0 ≤ (j : ℝ) - (r : ℝ) - d by linarith)])
theorem physical_overflow {W T h : ℝ} (hT : 0 ≤ T) (lt : T < W) (hh : 0 < h) :
    ENNReal.ofReal ((W-T)^2)*poissonMeasure (T/h).toNNReal (Ioi ⌊W/h⌋₊)≤ENNReal.ofReal (T*h) := by
  let r := (T/h).toNNReal
  have rco : (r:ℝ)=T/h := Real.coe_toNNReal _ (div_nonneg hT hh.le)
  have gap : (r:ℝ)+(W-T)/h≤(⌊W/h⌋₊:ℝ)+1 := by
    rw [rco,←add_div,add_sub_cancel];exact (Nat.lt_floor_add_one _).le
  have cost := overflow_cost r ⌊W/h⌋₊ (div_nonneg (sub_nonneg.mpr lt.le) hh.le) gap
  have scale : (W-T)^2=h^2*((W-T)/h)^2 := by field_simp
  have rE : (r:ℝ≥0∞)=ENNReal.ofReal (T/h) := by rfl
  have sc : h^2*(T/h)=T*h := by field_simp
  rw [scale,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc,←sc,ENNReal.ofReal_mul (sq_nonneg _),←rE]
  exact mul_le_mul_right cost _
end A62U12.Ideal
