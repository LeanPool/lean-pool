/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedWeightLimit

/-! # C173 Native Grid Second Moment -/

@[expose] public section

open MeasureTheory Set Finset Filter
open scoped NNReal ENNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

omit [MeasurableSpace Ω] in
/-- Doubling each predictable drift gives the square-density identity,
including the original Gibbs weight. -/
theorem gridWeight_sq_with_initial (r : Ω → ℝ≥0∞) {v : ℕ → ℝ≥0}
    (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ) (w : Ω) :
    Call01.gridWeight r v a Y n w ^ 2 =
      r w * Call01.gridWeight r v (fun j ω i ↦ 2 * a j ω i) Y n w *
      ENNReal.ofReal (Real.exp (∑ j ∈ range n, ∑ i, (v j : ℝ) * (a j w i) ^ 2)) := by
  have hrow (j : ℕ) : gaussianLogFactor (v j) (a j w) (Y j w) +
      gaussianLogFactor (v j) (a j w) (Y j w) =
      gaussianLogFactor (v j) (fun i ↦ 2 * a j w i) (Y j w) +
        ∑ i, (v j : ℝ) * (a j w i) ^ 2 := by
    simp only [gaussianLogFactor, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum :
      (∑ j ∈ range n, gaussianLogFactor (v j) (a j w) (Y j w)) +
      (∑ j ∈ range n, gaussianLogFactor (v j) (a j w) (Y j w)) =
      (∑ j ∈ range n, gaussianLogFactor (v j) (fun i ↦ 2 * a j w i) (Y j w)) +
        ∑ j ∈ range n, ∑ i, (v j : ℝ) * (a j w i) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hrow j
  rw [gridWeight_eq_exp_log, gridWeight_eq_exp_log r v (fun j ω i ↦ 2 * a j ω i),
    mul_pow, pow_two (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, hsum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), pow_two]
  ac_rfl

/-- With the usual Gibbs start, the actual localized grid likelihood has a
fixed-radius second moment bound uniform in the number of cells. -/
theorem native_grid_second_moment [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {a u R τ : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : 0 ≤ u) (hR : 0 < R) (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (h0 : t 0 = 0) (n : ℕ) (hn : (t n : ℝ) ≤ τ) :
    let r := Call11.initialWeight path u
    let θ := fun j ↦ Call11.stoppedHeight path u R τ (t j : ℝ) (t j).coe_nonneg
    let v := fun j ↦ t (j + 1) - t j
    let Y := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
    (∫⁻ w, Call01.gridWeight r v θ Y n w ^ 2 ∂P) ≤
      ENNReal.ofReal ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
      Real.exp (((Fintype.card ι : ℝ) * u ^ 2 * R ^ 6 / (2 * T)) * τ)) := by
  let r := Call11.initialWeight path u
  let θ := fun j ↦ Call11.stoppedHeight path u R τ (t j : ℝ) (t j).coe_nonneg
  let v := fun j ↦ t (j + 1) - t j
  let Y := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
  let D := Call01.gridWeight r v (fun j w i ↦ 2 * θ j w i) Y n
  let c := gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T
  let L := (Fintype.card ι : ℝ) * u ^ 2 * R ^ 6 / (2 * T)
  change (∫⁻ w, Call01.gridWeight r v θ Y n w ^ 2 ∂P) ≤ ENNReal.ofReal (c * Real.exp (L * τ))
  have hNR (g : ι → ℝ) : 0 ≤ gibbsNormalizer g 0 K T := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hc : 0 ≤ c := div_nonneg (hNR _) (hNR _)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hr (w : Ω) : r w ≤ ENNReal.ofReal c := by
    change ENNReal.ofReal (c * Real.exp (-(u * ∑ i, (path.state 0 w i) ^ 4) / (4 * T))) ≤ _
    apply ENNReal.ofReal_le_ofReal
    have hz : -(u * ∑ i, (path.state 0 w i) ^ 4) / (4 * T) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr hz)
  have hm (w : Ω) : (∑ j ∈ range n, ∑ i, (v j : ℝ) * (θ j w i) ^ 2) ≤ L * τ := by
    calc
      _ ≤ ∑ j ∈ range n, L * ((t (j + 1) : ℝ) - t j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.mul_sum, mul_comm L, show (v j : ℝ) = _ from NNReal.coe_sub
          (ht.monotone (Nat.le_succ j))]
        exact mul_le_mul_of_nonneg_left
          (Call11.stoppedHeight_sq_bound path hT (t j).coe_nonneg hR w)
          (sub_nonneg.mpr (by exact_mod_cast ht.monotone (Nat.le_succ j)))
      _ = L * t n := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (t j : ℝ)), h0, NNReal.coe_zero,
          sub_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hL
  have hnorm : ∫⁻ w, D w ∂P = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (Call11.stopped_grid_with_doubled path (R := R) (τ := τ) ha hT hu hco ht h0 n).2
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (c * Real.exp (L * τ)) * D w ∂P := by
      apply lintegral_mono
      intro w
      change Call01.gridWeight r v θ Y n w ^ 2 ≤ ENNReal.ofReal (c * Real.exp (L * τ)) * D w
      rw [gridWeight_sq_with_initial, ENNReal.ofReal_mul hc]
      change r w * D w * _ ≤ (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (L * τ))) * D w
      rw [mul_right_comm (r w) (D w)]
      gcongr
      · exact hr w
      · exact hm w
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hnorm, mul_one]

end
end C173
