/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-! A lower-tail bound for a count of successes on independent coordinates. -/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

theorem corSavings_measure_half_of_compl {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {E : Set Ω} (hE : MeasurableSet E)
    (hbad : Q Eᶜ ≤ 2⁻¹) : (2 : ℝ≥0∞)⁻¹ ≤ Q E := by
  have hh : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have he := measure_add_measure_compl (μ := Q) hE
  rw [measure_univ, hh] at he
  apply (ENNReal.add_le_add_iff_right (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp
  exact he.ge.trans (add_le_add_right hbad _)

theorem corSavings_many_successes {ι X : Type*} [MeasurableSpace X]
    (M : Measure X) [IsProbabilityMeasure M] (S : Finset ι)
    (G : Set X) (hG : MeasurableSet G) (p : ℝ) (hp : 0 < p) (hprob : M.real G = p)
    (hsize : 8 ≤ (S.card : ℝ) * p ^ 2) :
    (2 : ℝ≥0∞)⁻¹ ≤ (Measure.infinitePi (fun _ : ι => M))
      {u | (S.card : ℝ) * p / 2 ≤ ∑ e ∈ S, G.indicator (fun _ => (1 : ℝ)) (u e)} := by
  let Q : Measure (ι → X) := Measure.infinitePi (fun _ => M)
  let Y : ι → (ι → X) → ℝ := fun e u => G.indicator (fun _ => 1) (u e)
  let N : (ι → X) → ℝ := fun u => ∑ e ∈ S, Y e u
  have hNeq : N = ∑ e ∈ S, Y e := by ext u; simp [N]
  have hY (e : ι) : Measurable (Y e) :=
    (measurable_const.indicator hG).comp (measurable_pi_apply e)
  have hYn (e : ι) (u : ι → X) : Y e u ∈ Icc (0 : ℝ) 1 := by
    by_cases h : u e ∈ G <;> simp [Y, h]
  have hLp (e : ι) : MemLp (Y e) 2 Q :=
    memLp_of_bounded (ae_of_all Q (hYn e)) (hY e).aestronglyMeasurable 2
  have hN : MemLp N 2 Q := hNeq ▸ (memLp_finsetSum' _ fun e _ => hLp e)
  have hmean (e : ι) : ∫ u, Y e u ∂Q = p := by
    change ∫ u, (G.indicator (fun _ => (1 : ℝ))) ((fun u : ι → X => u e) u) ∂Q = p
    rw [← integral_map (measurable_pi_apply e).aemeasurable
      (measurable_const.indicator hG).aestronglyMeasurable, Measure.infinitePi_map_eval]
    change ∫ y, G.indicator (1 : X → ℝ) y ∂M = p
    rw [integral_indicator_one hG, hprob]
  have hmeanN : ∫ u, N u ∂Q = (S.card : ℝ) * p := by
    dsimp only [N]
    rw [integral_finsetSum _ (fun e _ => (hLp e).integrable (by norm_num))]
    simp only [hmean, Finset.sum_const, nsmul_eq_mul]
  have hind : iIndepFun Y Q := iIndepFun_infinitePi (fun _ => measurable_const.indicator hG)
  have hvar (e : ι) : variance (Y e) Q ≤ 1 := by
    have hh := variance_le_sub_mul_sub (μ := Q) (ae_of_all Q (hYn e)) (hY e).aemeasurable
    rw [hmean, sub_zero] at hh
    have hp₁ : p ≤ 1 := by
      rw [← hprob]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one : M G ≤ 1))
    nlinarith only [hh, hp₁, sq_nonneg p]
  have hvarN : variance N Q ≤ S.card := by
    rw [hNeq, IndepFun.variance_sum (fun e _ => hLp e) (fun _ _ _ _ h => hind.indepFun h)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := S) (fun e _ => hvar e)
  let c : ℝ := (S.card : ℝ) * p / 2
  have hcard : 0 < (S.card : ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p)
    linarith
  have hc : 0 < c := by dsimp [c]; positivity
  change (2 : ℝ≥0∞)⁻¹ ≤ Q {u | c ≤ N u}
  apply corSavings_measure_half_of_compl (measurableSet_le measurable_const
    (Finset.measurable_sum _ fun e _ => hY e))
  have hsub : {u | c ≤ N u}ᶜ ⊆ {u | c ≤ |N u - ∫ v, N v ∂Q|} := by
    intro u hu
    change ¬ c ≤ N u at hu
    rw [mem_ofPred_eq, hmeanN]
    have h := neg_le_abs (N u - (S.card : ℝ) * p)
    dsimp only [c] at hu ⊢
    linarith only [h, lt_of_not_ge hu]
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hN hc).trans ?_)
  have hb : variance N Q / c ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
    have h := mul_le_mul_of_nonneg_left hsize hcard.le
    dsimp only [c]
    nlinarith only [hvarN, h]
  refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end FPPLattice
