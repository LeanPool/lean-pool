/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.FirstCrossing
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.MGFBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Two-sided exponential maximal tails, including the linear large-deviation regime. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem walk_exp_integrable (n k : ℕ) {a : ℝ} (ha : -Real.log 2 < a) :
    Integrable (fun w => Real.exp (a * geometricWalk w k)) (geometricSteps n) := by
  let f (i : Fin n) (j : ℕ) := Real.exp (a * (if i.val < k then centeredStep j else 0))
  have hf (i : Fin n) : Integrable (f i) geometricStep := by
    dsimp [f]
    split_ifs
    · exact (geometricStep_mgf a ha).1
    · simpa only [mul_zero, Real.exp_zero] using integrable_const (1 : ℝ)
  have he (w : Fin n → ℕ) : Real.exp (a * geometricWalk w k) = ∏ i, f i (w i) := by
    rw [geometricWalk, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  change Integrable (fun w : Fin n → ℕ => ∏ i, f i (w i)) (Measure.pi fun _ => geometricStep)
  exact Integrable.fintype_prod hf

private theorem walk_exp_integral (n : ℕ) (a : ℝ) :
    (∫ w, Real.exp (a * geometricWalk w n) ∂geometricSteps n) =
      (∫ j, Real.exp (a * centeredStep j) ∂geometricStep) ^ n := by
  simp_rw [geometricWalk_full, Finset.mul_sum, Real.exp_sum, geometricSteps]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := geometricStep)
      (fun j => Real.exp (a * centeredStep j)))

private theorem walk_signed_chernoff (n : ℕ) (a v C : ℝ) (ha : -Real.log 2 < a)
    (hC : (∫ j, Real.exp (a * centeredStep j) ∂geometricStep) ≤ Real.exp (C * a ^ 2)) :
    geometricSteps n {w | ∃ k : Fin (n + 1), v ≤ a * geometricWalk w k.val} ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (C * a ^ 2) - v)) := by
  let u : ℝ≥0 := ⟨Real.exp v, Real.exp_nonneg v⟩
  have hc : ConvexOn ℝ univ (fun x => Real.exp (a * x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    have hh := convexOn_exp.2
      (show a * x ∈ univ from mem_univ _) (show a * y ∈ univ from mem_univ _) hs ht hst
    simp only [smul_eq_mul] at hh ⊢
    rw [show a * (s * x + t * y) = s * (a * x) + t * (a * y) by ring]
    exact hh
  have hi := fun k => walk_exp_integrable n k ha
  have h := geometricWalk_first_crossing hc (by fun_prop) hi u
  let E := {w : Fin n → ℕ | ∃ k : Fin (n + 1), v ≤ a * geometricWalk w k.val}
  have he : {w : Fin n → ℕ | ∃ k : Fin (n + 1), (u : ℝ) ≤
      Real.exp (a * geometricWalk w k.val)} = E := by
    change {w | ∃ k : Fin (n + 1), Real.exp v ≤ Real.exp (a * geometricWalk w k.val)} = E
    simp only [E, Real.exp_le_exp]
  rw [he] at h
  have hset : (∫ w in E, Real.exp (a * geometricWalk w n) ∂geometricSteps n) ≤
      ∫ w, Real.exp (a * geometricWalk w n) ∂geometricSteps n :=
    setIntegral_le_integral (hi n) (Eventually.of_forall fun _ => Real.exp_nonneg _)
  have hpow := pow_le_pow_left₀ (integral_nonneg (fun _ => Real.exp_nonneg _) ) hC n
  rw [← Real.exp_natCast_mul, ← walk_exp_integral n a] at hpow
  have h' := h.trans (ENNReal.ofReal_le_ofReal (hset.trans hpow))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hr
  change Real.exp v * (geometricSteps n E).toReal ≤ _ at hr
  have hreal : (geometricSteps n E).toReal ≤ Real.exp ((n : ℝ) * (C * a ^ 2) - v) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos v)).mp
    rw [← Real.exp_add, show v + ((n : ℝ) * (C * a ^ 2) - v) = (n : ℝ) * (C * a ^ 2) by ring]
    exact hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top (geometricSteps n) E)]
  exact ENNReal.ofReal_le_ofReal hreal

theorem geometricWalk_max_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u →
      geometricSteps n {w | u ≤ geometricWalkMaximum w} ≤
        ENNReal.ofReal (2 * Real.exp (-c * min (u ^ 2 / (n + 1 : ℝ)) u)) := by
  obtain ⟨C, hC, hmgf⟩ := geometricStep_mgf_le
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b := min (Real.log 2 / 2) (1 / (2 * C))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b / 2, by positivity, ?_⟩
  intro n u hu
  let d := (n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let a := b * min (u / d) 1
  have ha : 0 ≤ a := mul_nonneg hb.le (le_min (div_nonneg hu hd.le) zero_le_one)
  have ha' : a ≤ Real.log 2 / 2 :=
    (mul_le_of_le_one_right hb.le (min_le_right _ _)).trans (min_le_left _ _)
  have hu' : d * a ≤ b * u := by
    calc
      d * a ≤ d * (b * (u / d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le) hd.le
      _ = b * u := by field_simp
  have hbC : 2 * C * b ≤ 1 := by
    have hh : b ≤ 1 / (2 * C) := min_le_right _ _
    linarith [(le_div_iff₀ (show 0 < 2 * C by positivity)).mp hh]
  have hcost : (n : ℝ) * (C * a ^ 2) ≤ a * u / 2 := by
    have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2 * C by positivity)
    have hbu := mul_le_mul_of_nonneg_right hbC hu
    have hdu : 2 * C * d * a ≤ u := by linarith
    have hm := mul_le_mul_of_nonneg_right hdu ha
    have hnd := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ d by dsimp [d]; linarith)
      (show 0 ≤ C * a ^ 2 by positivity)
    nlinarith
  have hscale : a * u / 2 = b / 2 * min (u ^ 2 / d) u := by
    have hm : min (u / d) 1 * u = min (u ^ 2 / d) u := by
      rw [min_mul_of_nonneg _ _ hu, one_mul]
      congr 1
      ring
    rw [← hm]
    dsimp [a]
    ring
  let P := {w : Fin n → ℕ | ∃ k : Fin (n + 1), a * u ≤ a * geometricWalk w k.val}
  let N := {w : Fin n → ℕ | ∃ k : Fin (n + 1), a * u ≤ -a * geometricWalk w k.val}
  have hP : geometricSteps n P ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (C * a ^ 2) - a * u)) :=
    walk_signed_chernoff n a (a * u) C (by linarith) (hmgf a (by rwa [abs_of_nonneg ha]))
  have hN : geometricSteps n N ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (C * a ^ 2) - a * u)) := by
    simpa only [neg_sq] using
      walk_signed_chernoff n (-a) (a * u) C (by linarith)
        (hmgf (-a) (by rwa [abs_neg, abs_of_nonneg ha]))
  have hs : {w : Fin n → ℕ | u ≤ geometricWalkMaximum w} ⊆ P ∪ N := by
    intro w hw
    obtain ⟨k, hk⟩ := le_geometricWalkMaximum_iff.mp hw
    rcases le_abs.mp hk with h | h
    · exact Or.inl ⟨k, mul_le_mul_of_nonneg_left h ha⟩
    · exact Or.inr ⟨k, by simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left h ha⟩
  have hExp : Real.exp ((n : ℝ) * (C * a ^ 2) - a * u) ≤
      Real.exp (-(b / 2) * min (u ^ 2 / d) u) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← hscale]
    linarith
  calc
    _ ≤ geometricSteps n P + geometricSteps n N :=
      (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(b / 2) * min (u ^ 2 / d) u)) +
        ENNReal.ofReal (Real.exp (-(b / 2) * min (u ^ 2 / d) u)) :=
      add_le_add (hP.trans (ENNReal.ofReal_le_ofReal hExp)) (hN.trans (ENNReal.ofReal_le_ofReal
        hExp))
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]

end KPZDirectedLandscape.KPZFixedPoint
