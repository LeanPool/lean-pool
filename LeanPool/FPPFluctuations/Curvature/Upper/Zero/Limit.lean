/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Defs
public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Comparison
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Weighted
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Lipschitz
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Identification of the winning derivatives by finite differences (pl:1124–1140, 1162). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "step" => (fun k : ℕ => 1 / ((k : ℝ) + 1))

private theorem upper_zero_taylor {g : ℝ → ℝ} {D : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u)
    (hD : ∀ u v, |deriv g u - deriv g v| ≤ D * |u - v|) (hD₀ : 0 ≤ D) (x a : ℝ) :
    |g (x + a) - g x - a * deriv g x| ≤ D * a ^ 2 := by
  let f (u : ℝ) := g (x + a * u) - (a * u) * deriv g x
  have hf (u : ℝ) : HasDerivAt f (a * (deriv g (x + a * u) - deriv g x)) u := by
    have hu := (hasDerivAt_id u).const_mul a
    convert ((hd _).comp u (hu.const_add x)).sub (hu.mul_const (deriv g x)) using 1
    all_goals first | rfl | simp only [id_eq]; ring
  have hb (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ‖a * (deriv g (x + a * u) - deriv g x)‖ ≤ D * a ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hD _ _) (abs_nonneg _)).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
    calc
      _ = (D * |a| ^ 2) * u := by ring
      _ ≤ (D * |a| ^ 2) * 1 := mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg hD₀ (sq_nonneg _))
      _ = _ := by rw [mul_one, sq_abs]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (hf u).hasDerivWithinAt) hb 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, mul_one, f, mul_zero, add_zero, zero_mul] at h
  convert h using 1
  ring_nf

private theorem upper_zero_penalty_lipschitz {g : ℝ → ℝ} {L : ℝ}
    (hd : ∀ u, HasDerivAt g (deriv g u) u) (hL : ∀ u, |deriv g u| ≤ L) :
    ∀ x y, |g x - g y| ≤ L * |x - y| := by
  intro x y
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => (Real.norm_eq_abs _).trans_le (hL u))
      (mem_univ y) (mem_univ x)

private theorem upper_zero_offer_error (g : ℝ → ℝ) (L R ξ r X : ℝ)
    (hξ : 0 < ξ) (hr : |r| ≤ R)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) (a : Bool) :
    |(if a then g (X + ξ) else g (X - ξ) + 2 * ξ * r) - g X| ≤ (L + 2 * R) * ξ := by
  have hR := (abs_nonneg r).trans hr
  cases a
  · have hb := hg (X - ξ) X
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hξ] at hb
    have hc : |2 * ξ * r| ≤ 2 * ξ * R := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ξ)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    simp only [Bool.false_eq_true, ite_false]
    rw [add_sub_right_comm]
    exact (abs_add_le ..).trans (by linarith only [hb, hc])
  · have hb := hg (X + ξ) X
    rw [add_sub_cancel_left, abs_of_pos hξ] at hb
    simp only [ite_true]
    exact hb.trans (by nlinarith only [hR, hξ])

private theorem upper_zero_real_le_of_add_le {v : EReal} {a b : ℝ}
    (hne : v ≠ ⊥) (hnt : v ≠ ⊤) (h : v + (a : EReal) ≤ v + (b : EReal)) : a ≤ b := by
  rw [← EReal.coe_toReal hnt hne, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact le_of_add_le_add_left h

/-- A winning pair tests the original field at any displacement of a single center. -/
theorem upper_zero_two_offer_increment (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : Plane) (f : Plane → ℝ)
    (hrep : ∀ u, b.penalized μ φ ω u = (f u : EReal))
    (L D R ξ r : ℝ) (hD₀ : 0 ≤ D) (hξ : 0 < ξ) (hr : |r| ≤ R)
    (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ L)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (a : Bool) (i k : ℤ)
    (hwin : b.twoOffer μ φ ξ r ω z a i k = b.twoMin μ φ ξ r ω z)
    :
    let X : Fin 2 → ℝ := fun l => if l = 0 then b.startHeight i - z 0
      else b.endHeight k - z 1
    (∀ (q : Fin 2) (s : ℝ), f (z + EuclideanSpace.single q s) - f z ≤
      -s * deriv (φ q) (X q) + D * s ^ 2 + 2 * ((L + 2 * R) * ξ)) ∧
    (if a then deriv (φ 0) (X 0) ≤ r + D * ξ else r ≤ deriv (φ 0) (X 0) + D * ξ) := by
  let X := b.startHeight i - z 0
  let Y := b.endHeight k - z 1
  let E := (L + 2 * R) * ξ
  let g (a : Bool) := if a then φ 0 (X + ξ) else φ 0 (X - ξ) + 2 * ξ * r
  let v := b.kernel μ ω i k
  have hbase (i' k' : ℤ) :
      (f z : EReal) ≤ b.penaltyPair μ φ ω z i' k' :=
    (hrep z ▸ (iInf_le_of_le i' (iInf_le _ k') :
      b.penalized μ φ ω z ≤ _))
  have hshift (i' k' : ℤ) :
      |φ 0 (b.startHeight i' - z 0 + ξ) - φ 0 (b.startHeight i' - z 0)| ≤ E :=
    upper_zero_offer_error (φ 0) L R ξ r _ hξ hr
      (upper_zero_penalty_lipschitz (hd 0) (hL 0)) true
  have hupper : b.twoMin μ φ ξ r ω z ≤ ((f z + E : ℝ) : EReal) := by
    have hupper' : b.twoMin μ φ ξ r ω z + ((-E : ℝ) : EReal) ≤ (f z : EReal) := by
      rw [← hrep]
      refine le_iInf₂ fun i' k' => ?_
      apply le_trans (add_le_add_left (show b.twoMin μ φ ξ r ω z ≤
        b.twoOffer μ φ ξ r ω z true i' k' from iInf_le_of_le true
          (iInf_le_of_le i' (iInf_le _ k'))) _)
      simp only [UpperZeroFrame.twoOffer, UpperZeroFrame.offerPenalty, UpperZeroFrame.penaltyPair,
        ite_true, add_assoc,
        ← EReal.coe_add]
      apply add_le_add_right
      rw [EReal.coe_le_coe_iff]
      linarith only [(abs_le.mp (hshift i' k')).2]
    have hh := add_le_add_left hupper' (E : EReal)
    simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] using hh
  have hval : b.twoOffer μ φ ξ r ω z a i k = v + ((g a + φ 1 Y : ℝ) : EReal) := rfl
  have hvbot : v ≠ ⊥ := by
    intro he
    have hh := hbase i k
    change (f z : EReal) ≤ v + ((φ 0 X + φ 1 Y : ℝ) : EReal) at hh
    rw [he, EReal.bot_add] at hh
    exact (EReal.bot_lt_coe _).not_ge hh
  have hvtop : v ≠ ⊤ := by
    intro he
    have hh := hupper
    rw [← hwin, hval, he, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hh
    exact (EReal.coe_lt_top _).not_ge hh
  have herror := (abs_le.mp (upper_zero_offer_error (φ 0) L R ξ r X hξ hr
    (upper_zero_penalty_lipschitz (hd 0) (hL 0)) a)).1
  have hpair : v.toReal + φ 0 X + φ 1 Y ≤ f z + 2 * E := by
    rw [← hwin, hval, ← EReal.coe_toReal hvtop hvbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hupper
    linarith only [hupper, herror]
  have htest (u : Plane) :
      f u ≤ v.toReal + (φ 0 (b.startHeight i - u 0) + φ 1 (b.endHeight k - u 1)) := by
    have hh : (f u : EReal) ≤ b.penaltyPair μ φ ω u i k :=
      hrep u ▸ (iInf_le_of_le i (iInf_le _ k) : b.penalized μ φ ω u ≤ _)
    change _ ≤ v + _ at hh
    rwa [← EReal.coe_toReal hvtop hvbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  refine ⟨?_, ?_⟩
  · intro q s
    have hstep := htest (z + EuclideanSpace.single q s)
    have hq : q = 0 ∨ q = 1 := by fin_cases q <;> decide
    have hn01 : (0 : Fin 2) ≠ 1 := by decide
    have hn10 : (1 : Fin 2) ≠ 0 := Ne.symm hn01
    rcases hq with rfl | rfl
    · have ht := (abs_le.mp (upper_zero_taylor (hd 0) (hD 0) hD₀ X (-s))).2
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true, hn10, ite_false, add_zero] at hstep
      rw [show b.startHeight i - (z 0 + s) = X + -s by dsimp [X]; ring] at hstep
      dsimp only
      simp only [ite_true]
      change f _ - f z ≤ -s * deriv (φ 0) X + D * s ^ 2 + 2 * E
      change _ ≤ v.toReal + (φ 0 (X + -s) + φ 1 Y) at hstep
      linarith only [hstep, hpair, show φ 0 (X + -s) - φ 0 X - (-s) * deriv (φ 0) X ≤ D * s ^ 2 by
        simpa only [neg_sq] using ht]
    · have ht := (abs_le.mp (upper_zero_taylor (hd 1) (hD 1) hD₀ Y (-s))).2
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true, hn01, ite_false, add_zero] at hstep
      simp only [hn10, ite_false]
      rw [show b.endHeight k - (z 1 + s) = Y + -s by dsimp [Y]; ring] at hstep
      change f _ - f z ≤ -s * deriv (φ 1) Y + D * s ^ 2 + 2 * E
      change _ ≤ v.toReal + (φ 0 X + φ 1 (Y + -s)) at hstep
      linarith only [hstep, hpair, show φ 1 (Y + -s) - φ 1 Y - (-s) * deriv (φ 1) Y ≤ D * s ^ 2 by
        simpa only [neg_sq] using ht]
  · have hcmp (a' : Bool) : g a ≤ g a' := by
      have hh : b.twoMin μ φ ξ r ω z ≤ b.twoOffer μ φ ξ r ω z a' i k :=
        iInf_le_of_le a' (iInf_le_of_le i (iInf_le _ k))
      rw [← hwin, hval] at hh
      change v + ((g a + φ 1 Y : ℝ) : EReal) ≤ v + ((g a' + φ 1 Y : ℝ) : EReal) at hh
      exact le_of_add_le_add_right (upper_zero_real_le_of_add_le hvbot hvtop hh)
    have hp := abs_le.mp (upper_zero_taylor (hd 0) (hD 0) hD₀ X ξ)
    have hm := abs_le.mp (upper_zero_taylor (hd 0) (hD 0) hD₀ X (-ξ))
    rw [neg_sq, ← sub_eq_add_neg] at hm
    cases a
    · have hh := hcmp true
      change φ 0 (X - ξ) + 2 * ξ * r ≤ φ 0 (X + ξ) at hh
      change r ≤ deriv (φ 0) X + D * ξ
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ξ by positivity)
      nlinarith only [hh, hp.2, hm.1]
    · have hh := hcmp false
      change φ 0 (X + ξ) ≤ φ 0 (X - ξ) + 2 * ξ * r at hh
      change deriv (φ 0) X ≤ r + D * ξ
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ξ by positivity)
      nlinarith only [hh, hp.1, hm.2]

private theorem upper_zero_clamp_sandwich {L a b p e : ℝ} (he : 0 ≤ e)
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

theorem upper_zero_two_offer_comparison (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (z : Plane) (U : Config 1 → Field) (hU : Measurable U)
    (hrep : ∀ᵐ ω ∂P, ∀ v, b.penalized μ φ ω v = (U ω v : EReal))
    (L D R ξ : ℝ) (hL₀ : 0 ≤ L) (hD₀ : 0 ≤ D) (hR : L ≤ R) (hξ : 0 < ξ)
    (hd : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ L)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (win : Config 1 × ℝ → Bool × ℤ × ℤ) (hm : Measurable win)
    (hwin : ∀ᵐ ω ∂P, ∀ r : ℝ, let a := win (ω, r)
      b.twoOffer μ φ ξ r ω z a.1 a.2.1 a.2.2 = b.twoMin μ φ ξ r ω z)
    (s : ℝ) (hs : 0 < s) :
    let q := scBalLimitDifference z (-s) L
    let T (f : Field) := (R - q 0 f) * (q 0 f + q 1 f)
    let e := D * s + 2 * ((L + 2 * R) * ξ) / s
    let G (ω : Config 1 × ℝ) := let a := win ω
      if a.1 then deriv (φ 0) (b.startHeight a.2.1 - z 0 + ξ) +
        deriv (φ 1) (b.endHeight a.2.2 - z 1) else 0
    |(∫ r in (-R)..R, ∫ ω, G (ω, r) ∂P) - ∫ ω, T (U ω) ∂P| ≤
      (4 * R + 4 * L) * ((∫ ω, scBalLimitGap z s L (U ω) ∂P) + e) +
        (2 * R + 4 * L) * (D * ξ) := by
  dsimp only
  let q := scBalLimitDifference z (-s) L
  let T (f : Field) := (R - q 0 f) * (q 0 f + q 1 f)
  let e := D * s + 2 * ((L + 2 * R) * ξ) / s
  let G (ω : Config 1 × ℝ) := let a := win ω
    if a.1 then deriv (φ 0) (b.startHeight a.2.1 - z 0 + ξ) +
      deriv (φ 1) (b.endHeight a.2.2 - z 1) else 0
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
  have hx : Measurable (fun ω : Config 1 × ℝ => b.startHeight (win ω).2.1 - z 0) :=
    ((measurable_of_countable b.startHeight).comp hm.snd.fst).sub_const _
  have hy : Measurable (fun ω : Config 1 × ℝ => b.endHeight (win ω).2.2 - z 1) :=
    ((measurable_of_countable b.endHeight).comp hm.snd.snd).sub_const _
  have hG : Measurable G :=
    ((hder 0).comp (hx.add_const ξ) |>.add ((hder 1).comp hy)).ite
      (measurableSet_eq_fun hm.fst measurable_const) measurable_const
  have hGb (ω : Config 1 × ℝ) : |G ω| ≤ 2 * L := by
    dsimp only [G]
    split
    · exact (abs_add_le ..).trans (by
        linarith only [hL 0 (b.startHeight (win ω).2.1 - z 0 + ξ),
          hL 1 (b.endHeight (win ω).2.2 - z 1)])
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
    let X (r : ℝ) := b.startHeight (win (ω, r)).2.1 - z 0
    let Y (r : ℝ) := b.endHeight (win (ω, r)).2.2 - z 1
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
      obtain ⟨hincr, htest⟩ := upper_zero_two_offer_increment b μ φ ω z (U ω) hr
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
        exact (upper_zero_clamp_sandwich he (hL k _) hpos hneg).trans (by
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

/-- The first-offer comparison yields a weighted derivative identity for the limiting test law. -/
theorem upper_zero_limit_weighted
    (c : ℕ → UpperZeroFrame) (μ : PtNorm 1) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (z : Plane)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ v,
      (c j).penalized μ (φ j) ω v = (U j ω v : EReal))
    (Λ : ProbabilityMeasure Field) (W : Field → Field) (hW : Continuous W)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 (Λ.map W)))
    (L D R : ℝ) (hL₀ : 0 ≤ L) (hD₀ : 0 ≤ D) (hR : L ≤ R)
    (ξ B : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j) (hξlim : Tendsto ξ atTop (𝓝 0))
    (hBlim : Tendsto B atTop (𝓝 0))
    (hpen : ∀ᶠ j in atTop,
      (∀ i u, HasDerivAt (φ j i) (deriv (φ j i) u) u) ∧
      (∀ i u, |deriv (φ j i) u| ≤ L) ∧
      ∀ i u v, |deriv (φ j i) u - deriv (φ j i) v| ≤ D * |u - v|)
    (win : ℕ → Config 1 × ℝ → Bool × ℤ × ℤ) (hm : ∀ j, Measurable (win j))
    (hwin : ∀ᶠ j in atTop,
      (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win j (ω, r)
        (c j).twoOffer μ (φ j) (ξ j) r ω z a.1 a.2.1 a.2.2 =
          (c j).twoMin μ (φ j) (ξ j) r ω z) ∧
      |∫ r in (-R)..R, ∫ ω,
        let a := win j (ω, r)
        if a.1 then deriv (φ j 0) ((c j).startHeight a.2.1 - z 0 + ξ j) +
          deriv (φ j 1) ((c j).endHeight a.2.2 - z 1) else 0 ∂P| ≤ B j)
    (p : Fin 2 → Field → ℝ)
    (hp : ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k => scBalLimitDifference z (ε * step k) L i (W f)) atTop (𝓝 (p i f))) :
    (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂(Λ : Measure Field)) = 0 := by
  let q (s : ℝ) := scBalLimitDifference z (-s) L
  let T (s : ℝ) (f : Field) := (R - q s 0 f) * (q s 0 f + q s 1 f)
  let G (s : ℝ) := scBalLimitGap z s L
  have hR₀ := hL₀.trans hR
  have hcT (s : ℝ) : Continuous (T s) :=
    (continuous_const.sub (sc_bal_limit_difference_continuous z (-s) L 0)).mul
      ((sc_bal_limit_difference_continuous z (-s) L 0).add (sc_bal_limit_difference_continuous z
        (-s) L 1))
  have hb (s : ℝ) (i : Fin 2) (f : Field) : |q s i f| ≤ L := sc_bal_limit_clamp_abs _ _ hL₀
  have hTb (s : ℝ) (f : Field) : |T s f| ≤ (R + L) * (2 * L) := by
    rw [show T s f = (R - q s 0 f) * (q s 0 f + q s 1 f) from rfl, abs_mul]
    exact mul_le_mul
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hR₀]; linarith only [hb s 0 f]))
      ((abs_add_le ..).trans (by linarith only [hb s 0 f, hb s 1 f]))
      (abs_nonneg _) (by positivity)
  have htest (g : Field → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ f, |g f| ≤ M) :
      Tendsto (fun j => ∫ ω, g (U j ω) ∂P) atTop (𝓝 (∫ f, g (W f) ∂(Λ : Measure Field))) := by
    have hh := sc_bal_tendsto_integral_test P U hU _ hlim g hg M hM
    change Tendsto _ _ (𝓝 (∫ f, g f ∂Measure.map W (Λ : Measure Field))) at hh
    rwa [integral_map hW.measurable.aemeasurable hg.measurable.aestronglyMeasurable] at hh
  have hfinite (s : ℝ) (hs : 0 < s) : |∫ f, T s (W f) ∂(Λ : Measure Field)| ≤
      (4 * R + 4 * L) * ((∫ f, G s (W f) ∂(Λ : Measure Field)) + D * s) := by
    have ht := (htest (T s) (hcT s) _ (hTb s)).abs
    have hg := htest (G s) (sc_bal_limit_gap_continuous z s L) _
      (sc_bal_limit_gap_abs z s L hL₀)
    let e (j : ℕ) := D * s + 2 * ((L + 2 * R) * ξ j) / s
    have he : Tendsto e atTop (𝓝 (D * s)) := by
      simpa only [e, mul_zero, zero_div, add_zero] using
        (((hξlim.const_mul (L + 2 * R)).const_mul 2).div_const s).const_add (D * s)
    have hlast : Tendsto (fun j => (2 * R + 4 * L) * (D * ξ j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hξlim.const_mul D).const_mul (2 * R + 4 * L)
    apply le_of_tendsto_of_tendsto ht
      (show Tendsto (fun j => B j + ((4 * R + 4 * L) * ((∫ ω, G s (U j ω) ∂P) + e j) +
        (2 * R + 4 * L) * (D * ξ j))) atTop _ from by
          simpa only [zero_add, add_zero] using hBlim.add (((hg.add he).const_mul _).add hlast))
    filter_upwards [hrep, hpen, hwin] with j hj hpj hwj
    have hh := upper_zero_two_offer_comparison (c j) μ (φ j) P z (U j) (hU j)
      hj L D R (ξ j) hL₀ hD₀ hR (hξ j) hpj.1 hpj.2.1 hpj.2.2 (win j) (hm j) hwj.1 s hs
    dsimp only at hh
    let I : ℝ := ∫ r in (-R)..R, ∫ ω,
      let a := win j (ω, r)
      if a.1 then deriv (φ j 0) ((c j).startHeight a.2.1 - z 0 + ξ j) +
        deriv (φ j 1) ((c j).endHeight a.2.2 - z 1) else 0 ∂P
    have htri := abs_sub_le (∫ ω, T s (U j ω) ∂P) I 0
    rw [sub_zero, sub_zero, abs_sub_comm _ I] at htri
    exact htri.trans ((add_le_add hh hwj.2).trans_eq (add_comm _ _))
  have hGlim : Tendsto (fun k => ∫ f, G (step k) (W f) ∂(Λ : Measure Field)) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := (Λ : Measure Field))
      (fun _ => 4 * L) (F := fun k f => G (step k) (W f)) (f := fun _ => 0)
      (fun k => ((sc_bal_limit_gap_continuous z (step k) L).comp
        hW).measurable.aestronglyMeasurable)
      (integrable_const _) (fun k => .of_forall fun f => by
        rw [Real.norm_eq_abs]; exact sc_bal_limit_gap_abs z _ L hL₀ (W f)) ?_
    · rwa [integral_zero] at hh
    · filter_upwards [hp] with f hf
      have hh (i : Fin 2) := (hf i 1 (Or.inl rfl)).sub (hf i (-1) (Or.inr rfl))
      simpa only [G, scBalLimitGap, one_mul, neg_one_mul, sub_self, abs_zero, add_zero] using
        (hh 0).abs.add (hh 1).abs
  have htlim : Tendsto (fun k => ∫ f, T (step k) (W f) ∂(Λ : Measure Field)) atTop
      (𝓝 (∫ f, (R - p 0 f) * (p 0 f + p 1 f) ∂(Λ : Measure Field))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (R + L) * (2 * L))
      (fun k => ((hcT _).comp hW).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun f => by rw [Real.norm_eq_abs]; exact hTb _ _)
    filter_upwards [hp] with f hf
    have hh (i : Fin 2) := hf i (-1) (Or.inr rfl)
    simpa only [T, q, Function.comp_apply, neg_one_mul] using (tendsto_const_nhds.sub (hh 0)).mul
      ((hh 0).add (hh 1))
  have herr := (hGlim.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)).const_mul
    (4 * R + 4 * L)
  simp only [mul_zero, add_zero] at herr
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto htlim.abs herr
    (.of_forall fun k => hfinite _ (by positivity))) (abs_nonneg _))

theorem upper_zero_lipschitz_penalized (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (f : Plane → ℝ)
    (hrep : ∀ z, b.penalized μ φ ω z = (f z : EReal))
    (L : ℝ≥0) (hd : ∀ i u, DifferentiableAt ℝ (φ i) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ (L : ℝ)) :
    ∀ z z', |f z - f z'| ≤ (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|) := by
  intro x y
  have honedir (z z' : Plane) : f z - f z' ≤ (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|) := by
    let B := (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|)
    have hcomp (i : Fin 2) (u : ℝ) :
        φ i (u - z i) - φ i (u - z' i) ≤ (L : ℝ) * |z i - z' i| := by
      have hh := sc_tight_penalty_lipschitz (hd i) (hL i) (u - z i) (u - z' i)
      rw [show (u - z i) - (u - z' i) = -(z i - z' i) by ring, abs_neg] at hh
      exact (le_abs_self _).trans hh
    have h : ((f z - B : ℝ) : EReal) ≤ (f z' : EReal) := by
      rw [← hrep z']
      refine le_iInf₂ fun i k => ?_
      have he : (f z : EReal) ≤ b.penaltyPair μ φ ω z i k := by
        rw [← hrep z]
        exact iInf_le_of_le i (iInf_le _ k)
      rw [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg]
      refine (add_le_add_left he _).trans ?_
      simp only [← EReal.coe_neg, UpperZeroFrame.penaltyPair, add_assoc,
        ← EReal.coe_add]
      apply add_le_add_right
      rw [EReal.coe_le_coe_iff]
      dsimp only [B]
      rw [mul_add]
      linarith only [hcomp 0 (b.startHeight i), hcomp 1 (b.endHeight k)]
    exact sub_le_comm.mp (EReal.coe_le_coe_iff.mp h)
  apply abs_le.mpr
  have h := honedir y x
  rw [abs_sub_comm (y 0), abs_sub_comm (y 1)] at h
  exact ⟨by linarith only [h], honedir x y⟩


end FPPCurvature
