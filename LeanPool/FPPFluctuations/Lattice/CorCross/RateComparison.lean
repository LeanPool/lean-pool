/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Free crossing bounds by repetition and a connection closing the displacement. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corCross_freeEvent_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (x y : Vertex 1) (t : ℝ) :
    P (corFreeEvent x y t) = P (corFreeEvent 0 (y - x) t) := by
  have he : translate x ⁻¹' corFreeEvent 0 (y - x) t = corFreeEvent x y t := by
    ext ω
    simp only [mem_preimage, corFreeEvent, mem_ofPred_eq, passageTime_translate,
      zero_add, sub_add_cancel]
  rw [← he]
  exact (IsIIDWeights.measurePreserving_translate hP x).measure_preimage
    (corFreeEvent_measurable 0 (y - x) t).nullMeasurableSet

theorem corCross_freeEvent_reverse (u v : Vertex 1) (t : ℝ) :
    corFreeEvent u v t = corFreeEvent v u t := by
  ext ω
  simp only [corFreeEvent, mem_ofPred_eq, passageTime_symm ω u v]

private theorem corCross_prob_repeat {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (q : Vertex 1) (t : ℝ) (n : ℕ) :
    P (corFreeEvent 0 q t) ^ n ≤ P (corFreeEvent 0 (n • q) ((n : ℝ) * t)) := by
  induction n with
  | zero =>
    simp [corFreeEvent, passageTime_self]
  | succ n ih =>
    rw [pow_succ, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih le_rfl).trans
      (corFreeEvent_measure_mul_le hP (n • q) q ((n : ℝ) * t) t)

private theorem corCross_exp_add (r s : ℝ) :
    ENNReal.ofReal (Real.exp (r + s)) =
      ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (Real.exp s) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem corCross_exp_mul_nat (r : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * r)) =
      ENNReal.ofReal (Real.exp r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, corCross_exp_add, ih, pow_succ]

private theorem corCross_measure_ray_upper (P : Measure (Config 1)) (μ : PtNorm 1)
    (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a r : ℝ)
    (hr : ((r / corRadius k z.val : ℝ) : EReal) ≤ corRate P μ k z a) (n : ℕ) :
    P (corFreeEvent 0 ((n + 1) • z.val)
      ((n + 1 : ℝ) * (μ.val (point z.val) - a * corRadius k z.val))) ≤
      ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * -r)) := by
  have hrad : 0 < (corRadius k z.val : ℝ) := by exact_mod_cast corRadius_pos k z.property
  have hd : 0 < (n + 1 : ℝ) * corRadius k z.val := by positivity
  have hterm := hr.trans (iInf_le (corRateTerm P μ k z a) n)
  rw [corRateTerm_eq_freeCost] at hterm
  have hcost := (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hd) (EReal.coe_ne_top _)).mp hterm
  rw [← EReal.coe_mul, show r / (corRadius k z.val : ℝ) *
    ((n + 1 : ℝ) * corRadius k z.val) = (n + 1 : ℝ) * r by field_simp] at hcost
  apply ENNReal.log_le_log_iff.mp
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    show (n + 1 : ℝ) * -r = -((n + 1 : ℝ) * r) by ring, EReal.coe_neg]
  simpa only [corFreeCost, neg_neg, Nat.cast_add, Nat.cast_one] using
    (EReal.neg_le_neg_iff.mpr hcost)

private theorem corCross_eventually_bridge (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1)
    (hzero : ∀ (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ), a < 0 →
      Tendsto (corRateTerm P μ 0 z a) atTop (𝓝 0))
    (v : Vertex 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * -η)) ≤
        P (corFreeEvent 0 ((n + 1) • v) ((n + 1 : ℝ) * (μ.val (point v) + ε))) := by
  by_cases hv : v = 0
  · subst v
    apply Eventually.of_forall
    intro n
    have hset : corFreeEvent 0 ((n + 1) • (0 : Vertex 1))
        ((n + 1 : ℝ) * (μ.val (point 0) + ε)) = univ := by
      ext ω
      simp only [corFreeEvent, nsmul_zero, mem_ofPred_eq, passageTime_self, NNReal.coe_zero,
        point_zero, map_zero, zero_add, mem_univ, iff_true]
      positivity
    rw [hset, measure_univ]
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hη.le)))).trans_eq
        ENNReal.ofReal_one
  let z : {z : Vertex 1 // z ≠ 0} := ⟨v, hv⟩
  let ℓ : ℝ := corRadius 0 v
  have hℓ : 0 < ℓ := Nat.cast_pos.mpr (corRadius_pos 0 hv)
  let a := -ε / ℓ
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hε) hℓ
  have ht : μ.val (point z.val) - a * corRadius 0 z.val = μ.val (point v) + ε := by
    change μ.val (point v) - (-ε / ℓ) * ℓ = _
    rw [div_mul_cancel₀ _ hℓ.ne']
    ring
  filter_upwards [(hzero z a ha).eventually_lt_const
    (EReal.coe_pos.mpr (div_pos hη hℓ))] with n hn
  rw [corRateTerm_eq_freeCost, ht] at hn
  have hd : 0 < (n + 1 : ℝ) * ℓ := by positivity
  have hcost := (EReal.div_lt_iff (EReal.coe_pos.mpr hd) (EReal.coe_ne_top _)).mp hn
  change _ < ((η / ℓ : ℝ) : EReal) * (((n + 1 : ℝ) * ℓ : ℝ) : EReal) at hcost
  rw [← EReal.coe_mul, show η / ℓ * ((n + 1 : ℝ) * ℓ) = (n + 1 : ℝ) * η by
    field_simp] at hcost
  apply ENNReal.log_le_log_iff.mp
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    show (n + 1 : ℝ) * -η = -((n + 1 : ℝ) * η) by ring, EReal.coe_neg]
  simpa only [corFreeCost, neg_neg, Nat.cast_add, Nat.cast_one, z] using
    (EReal.neg_le_neg_iff.mpr hcost.le)

/-- Repetition and an ordinary connection transfer a rate on the target ray to a free
crossing with a different displacement. -/
theorem corCross_measure_free_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1)
    (hzero : ∀ (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ), a < 0 →
      Tendsto (corRateTerm P μ 0 z a) atTop (𝓝 0))
    (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (q : Vertex 1) (a t r : ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hbudget : t + (μ.val (point (z.val - q)) + ε) ≤ μ.val (point z.val) - a * corRadius k z.val)
    (hr : ((r / corRadius k z.val : ℝ) : EReal) ≤ corRate P μ k z a) :
    P (corFreeEvent 0 q t) ≤ ENNReal.ofReal (Real.exp (-(r - η))) := by
  obtain ⟨n, hn⟩ := (corCross_eventually_bridge P μ hzero (z.val - q) hε hη).exists
  let m := n + 1
  let p := P (corFreeEvent 0 q t)
  let c := μ.val (point (z.val - q)) + ε
  have hn' : ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * -η)) ≤
      P (corFreeEvent 0 (m • (z.val - q)) ((m : ℝ) * c)) := by
    simpa only [m, c, Nat.cast_add, Nat.cast_one] using hn
  have h := (mul_le_mul' (corCross_prob_repeat hP q t m) hn').trans
    (corFreeEvent_measure_mul_le hP (m • q) (m • (z.val - q)) (m * t) (m * c))
  rw [← nsmul_add, add_sub_cancel, ← mul_add] at h
  have hray : P (corFreeEvent 0 (m • z.val)
      ((m : ℝ) * (μ.val (point z.val) - a * corRadius k z.val))) ≤
        ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * -r)) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      corCross_measure_ray_upper P μ k z a r hr n
  have hu := (h.trans (measure_mono (corFreeEvent_mono _ _
    (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg m : (0 : ℝ) ≤ _))))).trans
      hray
  change p ≤ _
  by_contra! hbad
  let e := ENNReal.ofReal (Real.exp (-(r - η)))
  have he : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : p ≠ ⊤ := measure_ne_top _ _
  have hb : e.toNNReal < p.toNNReal := by
    exact ENNReal.coe_lt_coe.mp (by simpa only [(ENNReal.coe_toNNReal he),
      (ENNReal.coe_toNNReal hp)] using hbad)
  have hpow : e ^ m < p ^ m := by
    have hc := ENNReal.coe_lt_coe.mpr
      ((pow_lt_pow_iff_left₀ bot_le bot_le (Nat.succ_ne_zero n)).mpr hb)
    simpa only [ENNReal.coe_pow, (ENNReal.coe_toNNReal he), (ENNReal.coe_toNNReal hp)] using hc
  have hmul := ENNReal.mul_lt_mul_right
    (show ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * -η)) ≠ 0 by positivity)
    ENNReal.ofReal_ne_top hpow
  dsimp only [e] at hmul
  rw [← corCross_exp_mul_nat, ← corCross_exp_add, Nat.cast_add, Nat.cast_one,
    show (n + 1 : ℝ) * -η + (n + 1 : ℝ) * -(r - η) = (n + 1 : ℝ) * -r by ring]
    at hmul
  rw [mul_comm] at hu
  exact (not_lt_of_ge hu) hmul

end FPPLattice
