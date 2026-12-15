/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Mean
public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Increment
public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Winner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Bounded finite differences approximate the endpoint derivatives in the integrated comparison. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

/-- Clipped signed difference quotient of the field along coordinate `q`. -/
@[expose] noncomputable def scBalLimitDifference (z : Plane) (s L : ℝ)
    (q : Fin 2) (f : Field) : ℝ :=
  scBalLimitClamp L (-(f (z + EuclideanSpace.single q s) - f z) / s)

theorem sc_bal_limit_difference_continuous (z : Plane) (s L : ℝ) (q : Fin 2) :
    Continuous (scBalLimitDifference z s L q) :=
  (sc_bal_limit_clamp_lipschitz L).continuous.comp
    ((((sc_bal_limit_eval_continuous _).sub (sc_bal_limit_eval_continuous _)).neg).div_const _)

/-- Sum of the discrepancies between the forward and backward coordinate quotients. -/
@[expose] noncomputable def scBalLimitGap (z : Plane) (s L : ℝ) (f : Field) : ℝ :=
  |scBalLimitDifference z s L 0 f - scBalLimitDifference z (-s) L 0 f| +
    |scBalLimitDifference z s L 1 f - scBalLimitDifference z (-s) L 1 f|

theorem sc_bal_limit_gap_continuous (z : Plane) (s L : ℝ) :
    Continuous (scBalLimitGap z s L) := by
  let hc := fun t q => sc_bal_limit_difference_continuous z t L q
  exact ((hc s 0).sub (hc (-s) 0)).abs.add ((hc s 1).sub (hc (-s) 1)).abs

theorem sc_bal_limit_gap_abs (z : Plane) (s L : ℝ) (hL : 0 ≤ L) (f : Field) :
    |scBalLimitGap z s L f| ≤ 4 * L := by
  have hb (t : ℝ) (q : Fin 2) : |scBalLimitDifference z t L q f| ≤ L :=
    sc_bal_limit_clamp_abs _ _ hL
  rw [scBalLimitGap, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  linarith only [abs_sub (scBalLimitDifference z s L 0 f) (scBalLimitDifference z (-s) L 0 f),
    abs_sub (scBalLimitDifference z s L 1 f) (scBalLimitDifference z (-s) L 1 f),
    hb s 0, hb (-s) 0, hb s 1, hb (-s) 1]

private theorem sc_bal_limit_clamp_sandwich {L a b p e : ℝ} (he : 0 ≤ e)
    (hp : |p| ≤ L) (ha : a ≤ p + e) (hb : p ≤ b + e) :
    |p - scBalLimitClamp L a| ≤ |scBalLimitClamp L a - scBalLimitClamp L b| + e := by
  have hm : Monotone (scBalLimitClamp L) := fun _ _ h =>
    max_le_max_left _ (min_le_min_left _ h)
  have hlip (x y : ℝ) : |scBalLimitClamp L x - scBalLimitClamp L y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (sc_bal_limit_clamp_lipschitz L).dist_le_mul x y
  have hpa : scBalLimitClamp L a ≤ scBalLimitClamp L p + e := by
    refine (hm ha).trans ?_
    have h := (abs_le.mp (hlip (p + e) p)).2
    rw [add_sub_cancel_left, abs_of_nonneg he] at h
    linarith only [h]
  have hpb : scBalLimitClamp L p ≤ scBalLimitClamp L b + e := by
    refine (hm hb).trans ?_
    have h := (abs_le.mp (hlip (b + e) b)).2
    rw [add_sub_cancel_left, abs_of_nonneg he] at h
    linarith only [h]
  rw [sc_bal_limit_clamp_eq _ _ hp] at hpa hpb
  apply abs_le.mpr
  constructor
  · linarith only [hpa, abs_nonneg (scBalLimitClamp L a - scBalLimitClamp L b)]
  · linarith only [hpb, neg_abs_le (scBalLimitClamp L a - scBalLimitClamp L b)]

theorem sc_bal_limit_two_offer_comparison (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (z : Plane) (U : Config 1 → Field) (hU : Measurable U)
    (hrep : ∀ᵐ ω ∂P, ∀ v, b.penalized μ 0 N φ ω v = (U ω v : EReal))
    (L D R ξ : ℝ) (hL₀ : 0 ≤ L) (hD₀ : 0 ≤ D) (hR : L ≤ R) (hξ : 0 < ξ)
    (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ L)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (win : Config 1 × ℝ → Bool × ℤ × ℤ) (hm : Measurable win)
    (hwin : ∀ᵐ ω ∂P, ∀ r : ℝ, let a := win (ω, r)
      b.twoOffer μ N φ ξ r ω z a.1 a.2.1 a.2.2 = b.twoMin μ N φ ξ r ω z)
    (s : ℝ) (hs : 0 < s) :
    let q := scBalLimitDifference z (-s) L
    let T (f : Field) := (R - q 0 f) * (q 0 f + q 1 f)
    let e := D * s + 2 * ((L + 2 * R) * ξ) / s
    let G (ω : Config 1 × ℝ) := let a := win ω
      if a.1 then deriv (φ 0) (b.startHeight μ a.2.1 - z 0 + ξ) +
        deriv (φ 1) (b.endHeight μ N a.2.2 - z 1) else 0
    |(∫ r in (-R)..R, ∫ ω, G (ω, r) ∂P) - ∫ ω, T (U ω) ∂P| ≤
      (4 * R + 4 * L) * ((∫ ω, scBalLimitGap z s L (U ω) ∂P) + e) +
        (2 * R + 4 * L) * (D * ξ) := by
  dsimp only
  let q := scBalLimitDifference z (-s) L
  let T (f : Field) := (R - q 0 f) * (q 0 f + q 1 f)
  let e := D * s + 2 * ((L + 2 * R) * ξ) / s
  let G (ω : Config 1 × ℝ) := let a := win ω
    if a.1 then deriv (φ 0) (b.startHeight μ a.2.1 - z 0 + ξ) +
      deriv (φ 1) (b.endHeight μ N a.2.2 - z 1) else 0
  let I := Ioc (-R) R
  let ν : Measure ℝ := volume.restrict I
  have hR₀ := hL₀.trans hR
  have he : 0 ≤ e := by dsimp [e]; positivity
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (volume : Measure ℝ).restrict I univ < ∞
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  have hb (i : Fin 2) (f : Field) : |q i f| ≤ L := sc_bal_limit_clamp_abs _ _ hL₀
  have hT : Continuous T :=
    (continuous_const.sub (sc_bal_limit_difference_continuous z (-s) L 0)).mul
      ((sc_bal_limit_difference_continuous z (-s) L 0).add (sc_bal_limit_difference_continuous z
        (-s) L 1))
  have hTb (f : Field) : |T f| ≤ (R + L) * (2 * L) := by
    rw [show T f = (R - q 0 f) * (q 0 f + q 1 f) from rfl, abs_mul]
    exact mul_le_mul
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hR₀]; linarith only [hb 0 f]))
      ((abs_add_le ..).trans (by linarith only [hb 0 f, hb 1 f]))
      (abs_nonneg _) (by positivity)
  have hder (i : Fin 2) : Measurable (deriv (φ i)) := measurable_deriv _
  have hx : Measurable (fun ω : Config 1 × ℝ => b.startHeight μ (win ω).2.1 - z 0) :=
    ((measurable_of_countable (b.startHeight μ)).comp hm.snd.fst).sub_const _
  have hy : Measurable (fun ω : Config 1 × ℝ => b.endHeight μ N (win ω).2.2 - z 1) :=
    ((measurable_of_countable (b.endHeight μ N)).comp hm.snd.snd).sub_const _
  have hG : Measurable G :=
    ((hder 0).comp (hx.add_const ξ) |>.add ((hder 1).comp hy)).ite
      (measurableSet_eq_fun hm.fst measurable_const) measurable_const
  have hGb (ω : Config 1 × ℝ) : |G ω| ≤ 2 * L := by
    dsimp only [G]
    split
    · exact (abs_add_le ..).trans (by
        linarith only [hL 0 (b.startHeight μ (win ω).2.1 - z 0 + ξ),
          hL 1 (b.endHeight μ N (win ω).2.2 - z 1)])
    · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL₀
  have hiG : Integrable G (P.prod ν) :=
    (integrable_const (2 * L)).mono' hG.aestronglyMeasurable (.of_forall hGb)
  have hiT : Integrable (fun ω => T (U ω)) P :=
    (integrable_const ((R + L) * (2 * L))).mono' (hT.measurable.comp hU).aestronglyMeasurable
      (.of_forall fun ω => hTb (U ω))
  have hiGap : Integrable (fun ω => scBalLimitGap z s L (U ω)) P :=
    (integrable_const (4 * L)).mono'
      ((sc_bal_limit_gap_continuous z s L).measurable.comp hU).aestronglyMeasurable
      (.of_forall fun ω => sc_bal_limit_gap_abs z s L hL₀ (U ω))
  have hmain : ∀ᵐ ω ∂P, |(∫ r, G (ω, r) ∂ν) - T (U ω)| ≤
      (4 * R + 4 * L) * (scBalLimitGap z s L (U ω) + e) + (2 * R + 4 * L) * (D * ξ) := by
    filter_upwards [hrep, hwin, hiG.prod_right_ae] with ω hr hw hi
    let u := q 0 (U ω)
    let v := q 1 (U ω)
    let E := scBalLimitGap z s L (U ω) + e
    let X (r : ℝ) := b.startHeight μ (win (ω, r)).2.1 - z 0
    let Y (r : ℝ) := b.endHeight μ N (win (ω, r)).2.2 - z 1
    have hE : 0 ≤ E := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) he
    have hcmp := sc_bal_limit_integrated_win_error hL₀ hR hE (mul_nonneg hD₀ hξ.le)
      (hb 0 (U ω)) (hb 1 (U ω)) (fun r => (win (ω, r)).1)
      (fun r => deriv (φ 0) (X r)) (fun r => deriv (φ 1) (Y r))
      (fun r => deriv (φ 0) (X r + ξ)) hi ?_
    · rw [intervalIntegral.integral_of_le (neg_le_self hR₀)] at hcmp
      change |(∫ r, G (ω, r) ∂ν) - T (U ω)| ≤ _ at hcmp
      convert hcmp using 1
      change (4 * R + 4 * L) * E + (2 * R + 4 * L) * (D * ξ) = _
      ring
    · intro r hrI
      have hrB : |r| ≤ R := abs_le.mpr ⟨hrI.1.le, hrI.2⟩
      obtain ⟨hincr, htest⟩ := sc_bal_limit_two_offer_increment b μ N φ ω z (U ω) hr
        L D R ξ r hD₀ hξ hrB hd hL hD (win (ω, r)).1 (win (ω, r)).2.1 (win (ω, r)).2.2 (hw r)
      let W (k : Fin 2) := if k = 0 then X r else Y r
      have hnear (k : Fin 2) : |deriv (φ k) (W k) - q k (U ω)| ≤ E := by
        have h₁ := hincr k s
        have h₂ := hincr k (-s)
        change (U ω) (z + EuclideanSpace.single k s) - (U ω) z ≤ _ at h₁
        change (U ω) (z + EuclideanSpace.single k (-s)) - (U ω) z ≤ _ at h₂
        have hpos : -(U ω (z + EuclideanSpace.single k (-s)) - U ω z) / (-s) ≤
            deriv (φ k) (W k) + e := by
          rw [div_neg, neg_div, neg_neg]
          apply (div_le_iff₀ hs).mpr
          dsimp only [e]
          rw [add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
          change _ ≤ -(-s) * deriv (φ k) (W k) + D * (-s) ^ 2 + 2 * ((L + 2 * R) * ξ) at h₂
          rw [neg_neg, neg_sq] at h₂
          have heq : D * s * s = D * s ^ 2 := by ring
          linarith only [h₂, heq]
        have hneg : deriv (φ k) (W k) ≤
            -(U ω (z + EuclideanSpace.single k s) - U ω z) / s + e := by
          apply le_of_mul_le_mul_right _ hs
          dsimp only [e]
          rw [add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
          change _ ≤ -s * deriv (φ k) (W k) + D * s ^ 2 + 2 * ((L + 2 * R) * ξ) at h₁
          have heq : D * s * s = D * s ^ 2 := by ring
          linarith only [h₁, heq]
        exact (sc_bal_limit_clamp_sandwich he (hL k _) hpos hneg).trans (by
          change |q k (U ω) - scBalLimitDifference z s L k (U ω)| + e ≤ E
          rw [abs_sub_comm]
          apply add_le_add_left
          have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
          rcases hk with rfl | rfl
          · exact le_add_of_nonneg_right (abs_nonneg _)
          · exact le_add_of_nonneg_left (abs_nonneg _))
      have hn : (1 : Fin 2) ≠ 0 := by decide
      have hp := hnear 0
      have hm' := hnear 1
      simp only [W, ite_true, hn, ite_false] at hp hm'
      refine ⟨hp, hm', ?_, htest⟩
      simpa only [add_sub_cancel_left, abs_of_pos hξ] using hD 0 (X r + ξ) (X r)
  change |(∫ r in (-R)..R, ∫ ω, G (ω, r) ∂P) - ∫ ω, T (U ω) ∂P| ≤ _
  rw [intervalIntegral.integral_of_le (neg_le_self hR₀)]
  change |(∫ r, ∫ ω, G (ω, r) ∂P ∂ν) - ∫ ω, T (U ω) ∂P| ≤ _
  rw [← integral_prod_symm G hiG, integral_prod G hiG, ← integral_sub hiG.integral_prod_left hiT]
  calc
    _ ≤ ∫ ω, |(∫ r, G (ω, r) ∂ν) - T (U ω)| ∂P :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := P) (fun ω => (∫ r, G (ω, r) ∂ν) - T (U ω)))
    _ ≤ ∫ ω, (4 * R + 4 * L) * (scBalLimitGap z s L (U ω) + e) +
        (2 * R + 4 * L) * (D * ξ) ∂P :=
      integral_mono_ae (hiG.integral_prod_left.sub hiT).norm
        (((hiGap.add (integrable_const e)).const_mul _).add (integrable_const _)) hmain
    _ = _ := by
      rw [integral_add (f := fun ω => (4 * R + 4 * L) * (scBalLimitGap z s L (U ω) + e))
        (g := fun _ => (2 * R + 4 * L) * (D * ξ))
        ((hiGap.add (integrable_const e)).const_mul _) (integrable_const _),
        integral_const_mul,
        integral_add (f := fun ω => scBalLimitGap z s L (U ω)) (g := fun _ => e)
          hiGap (integrable_const e)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, e]

end FPPLattice
