/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import Mathlib.Topology.Order.OrderClosed

/-! Harris concatenation of a rounded block and passage to the normalized finite rate limit. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powRate_repeat_probability
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (w : Vertex 1) (b : ℝ) (r : ℕ) :
    P (corFreeEvent 0 w b) ^ r ≤ P (corFreeEvent 0 (r • w) ((r : ℝ) * b)) := by
  induction r with
  | zero => simp [corFreeEvent, passageTime_self]
  | succ r ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    simpa only [Nat.succ_eq_add_one, add_nsmul, one_nsmul, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul] using corFreeEvent_measure_mul_le hP (r • w) w ((r : ℝ) * b) b

theorem powRate_limit_of_block
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0})
    (n : ℕ+) (w : Vertex 1) {H L B : ℝ}
    (hcost : μ.val (point w) + L + H / 2 ≤
      (n.val : ℝ) / (corRadius k z.val : ℝ) * μ.val (point z.val) + H)
    (hblock : ENNReal.ofReal (Real.exp (-B)) ≤ P (corFreeEvent 0 w (μ.val (point w) - H)))
    (hclose : (2 : ℝ≥0∞)⁻¹ ≤
      P (corFreeEvent 0 (n.val • z.val - corRadius k z.val • w) ((corRadius k z.val : ℝ) * L)))
    (hlim : Tendsto (corRateTerm P μ k z (H / (2 * n.val))) atTop
      (𝓝 (corRate P μ k z (H / (2 * n.val))))) :
    corRate P μ k z (H / (2 * n.val)) ≤ ((B + Real.log 2) / n.val : ℝ) := by
  let r := corRadius k z.val
  let b := μ.val (point w) - H
  let a := H / (2 * n.val)
  let t := μ.val (point z.val) - a * r
  let q := n.val • z.val - r • w
  have hr : 0 < (r : ℝ) := by exact_mod_cast corRadius_pos k z.property
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hend : r • w + q = n.val • z.val := by dsimp [q]; abel
  have hthreshold : (r : ℝ) * b + r * L ≤ n.val * t := by
    have hh := mul_le_mul_of_nonneg_left hcost hr.le
    change (r : ℝ) * (μ.val (point w) + L + H / 2) ≤
      r * ((n.val : ℝ) / r * μ.val (point z.val) + H) at hh
    have h₁ : (r : ℝ) * ((n.val : ℝ) / r * μ.val (point z.val) + H) =
        n.val * μ.val (point z.val) + r * H := by field_simp
    have h₂ : (n.val : ℝ) * t = n.val * μ.val (point z.val) - r * H / 2 := by
      dsimp only [t, a]
      field_simp
    rw [h₁] at hh
    rw [h₂]
    dsimp only [b]
    linarith only [hh]
  have hhalf : ENNReal.ofReal (Real.exp (-Real.log 2)) = (2 : ℝ≥0∞)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos]
    · norm_num
    · norm_num
  have hp : ENNReal.ofReal (Real.exp (-((r : ℝ) * B + Real.log 2))) ≤
      P (corFreeEvent 0 (n.val • z.val) (n.val * t)) := by
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hhalf,
      show -((r : ℝ) * B) = (r : ℝ) * (-B) by ring, Real.exp_natCast_mul, ENNReal.ofReal_pow
        (Real.exp_nonneg _)]
    calc
      _ ≤ P (corFreeEvent 0 (r • w) ((r : ℝ) * b)) * P (corFreeEvent 0 q ((r : ℝ) * L)) :=
        mul_le_mul' ((pow_le_pow_left hblock r).trans
          (powRate_repeat_probability hP w b r)) hclose
      _ ≤ P (corFreeEvent 0 (n.val • z.val) (n.val * t)) := by
        refine (corFreeEvent_measure_mul_le hP _ _ _ _).trans ?_
        rw [hend]
        exact measure_mono (corFreeEvent_mono _ _ hthreshold)
  have hc := EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hp)
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_neg, neg_neg] at hc
  change corFreeCost P z.val t n.val ≤ _ at hc
  let price := (r : ℝ) * B + Real.log 2
  have hc' (m : ℕ) : corFreeCost P z.val t (n.val * m) ≤ ((m : ℝ) * price : ℝ) := by
    induction m with
    | zero => simp [corFreeCost, corFreeEvent, passageTime_self]
    | succ m ih =>
      rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul, EReal.coe_add]
      exact (corFreeCost_concat hP z.val _ _ t t t (by rw [Nat.cast_add, add_mul])).trans
        (add_le_add ih hc)
  let i (m : ℕ) := n.val * (m + 1) - 1
  have hi (m : ℕ) : i m + 1 = n.val * (m + 1) := by
    dsimp only [i]
    exact Nat.sub_add_cancel (Nat.mul_pos n.pos (Nat.succ_pos m))
  have hit : Tendsto i atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id
    have hh := Nat.le_mul_of_pos_left (m + 1) n.pos
    have he := hi m
    dsimp
    omega
  have hterm (m : ℕ) : corRateTerm P μ k z a (i m) ≤ (price / ((n.val : ℝ) * r) : ℝ) := by
    have hcast : ((i m : ℕ) : ℝ) + 1 = (n.val : ℝ) * (m + 1 : ℝ) := by exact_mod_cast hi m
    rw [corRateTerm_eq_freeCost, hi, hcast]
    have hden : 0 ≤ (((n.val : ℝ) * (m + 1 : ℝ) * r : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have h := EReal.div_le_div_right_of_nonneg hden (hc' (m + 1))
    rw [← EReal.coe_div, Nat.cast_add, Nat.cast_one] at h
    convert h using 1
    congr 1
    field_simp
  have hlim' : Tendsto (corRateTerm P μ k z a ∘ i) atTop (𝓝 (corRate P μ k z a)) := hlim.comp hit
  have hdiv : (r * B + Real.log 2) / ((n.val : ℝ) * r) ≤ (B + Real.log 2) / n.val := by
    have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast (corRadius_pos k z.property : 1 ≤ r)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hr₁ hlog
    calc
      _ ≤ ((r : ℝ) * (B + Real.log 2)) / ((n.val : ℝ) * r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hh]
      _ = _ := by field_simp
  exact (le_of_tendsto' hlim' hterm).trans (EReal.coe_le_coe_iff.mpr hdiv)

end FPPLattice
