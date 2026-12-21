/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.RationalWeight
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A logarithmic lift compares normalized contours with the same winding about the pole. -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Pullback of a contour integrand by the map `η ↦ 1 + exp η`. -/
noncomputable def saddlesLiftWeight (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  f (1 + Complex.exp η) * Complex.exp η

private theorem saddle_compact_left_ball (K : Set ℂ) (hK : IsCompact K)
    (hne : K.Nonempty) (hleft : ∀ η ∈ K, η.re < 0) :
    ∃ c : ℂ, ∃ b : ℝ, K ⊆ Metric.ball c b ∧
      ∀ η ∈ Metric.ball c b, η.re < 0 := by
  obtain ⟨η₀, hη₀, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  let s := -η₀.re
  have hs : 0 < s := neg_pos.mpr (hleft _ hη₀)
  let L := (M ^ 2 + 1) / s
  have hL : 0 < L := by dsimp [L]; positivity
  have hmul : L * s = M ^ 2 + 1 := div_mul_cancel₀ _ hs.ne'
  have hηbound : s ≤ M := by
    have hc := Metric.mem_closedBall.mp (hM hη₀)
    rw [dist_zero_right] at hc
    exact (le_abs_self (-η₀.re)).trans ((by
      rw [abs_neg]
      exact Complex.abs_re_le_norm η₀ : |(-η₀.re)| ≤ ‖η₀‖).trans hc)
  have hlo : 0 < L - s / 2 := by
    nlinarith only [hmul, hs, mul_nonneg hs.le (sub_nonneg.mpr hηbound),
      mul_nonneg (show 0 ≤ M by linarith) (sub_nonneg.mpr hηbound)]
  refine ⟨(-L : ℝ), L - s / 2, ?_, ?_⟩
  · intro η hη
    have hre₀ : η.re ≤ η₀.re := hmax hη
    have hre : η.re ≤ -s := by simpa only [s, neg_neg] using hre₀
    have hn := Metric.mem_closedBall.mp (hM hη)
    rw [dist_zero_right] at hn
    have hsquare : ‖η - ((-L : ℝ) : ℂ)‖ ^ 2 = ‖η‖ ^ 2 + 2 * L * η.re + L ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hlo.le, hsquare]
    have hn2 := pow_le_pow_left₀ (norm_nonneg η) hn 2
    nlinarith only [hmul, hn2, mul_le_mul_of_nonneg_left hre hL.le, sq_nonneg s]
  · intro η hη
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have hre := Complex.re_le_norm (η - ((-L : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith only [hη, hre, hs]

private theorem saddle_lift_primitive_integral {f F : ℂ → ℂ} {g v : ℝ → ℂ} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (f (g t)) (g t))
    (hg : ∀ t, HasDerivAt g (v t) t)
    (hi : IntervalIntegrable (fun t => f (g t) * v t) volume a b) :
    (∫ t in a..b, f (g t) * v t) = F (g b) - F (g a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  simpa only [Function.comp_def, smul_apply, one_apply_eq_self, smul_eq_mul] using
    (hF t ht).complexToReal_fderiv.comp_hasDerivAt t (hg t)

/-- Two differentiable lifts in the left half-plane with the same period increment
give the same integral of a periodic holomorphic coefficient. -/
theorem saddles_periodic_lift_integral (f : ℂ → ℂ) (P : ℂ)
    (hf : ∀ η : ℂ, η.re < 0 → DifferentiableAt ℂ f η)
    (hP : Function.Periodic f P)
    (g₁ g₂ v₁ v₂ : ℝ → ℂ) (a b : ℝ)
    (hg₁ : ∀ t, HasDerivAt g₁ (v₁ t) t)
    (hg₂ : ∀ t, HasDerivAt g₂ (v₂ t) t)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (hl₁ : ∀ t ∈ uIcc a b, (g₁ t).re < 0)
    (hl₂ : ∀ t ∈ uIcc a b, (g₂ t).re < 0)
    (he₁ : g₁ b = g₁ a + P) (he₂ : g₂ b = g₂ a + P) :
    (∫ t in a..b, f (g₁ t) * v₁ t) = ∫ t in a..b, f (g₂ t) * v₂ t := by
  have hc₁ : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun t => (hg₁ t).continuousAt
  have hc₂ : Continuous g₂ :=
    continuous_iff_continuousAt.mpr fun t => (hg₂ t).continuousAt
  let K := g₁ '' uIcc a b ∪ g₂ '' uIcc a b
  have hK : IsCompact K :=
    (isCompact_uIcc.image hc₁).union (isCompact_uIcc.image hc₂)
  have hne : K.Nonempty := ⟨g₁ a, Or.inl ⟨a, left_mem_uIcc, rfl⟩⟩
  obtain ⟨c, s, hball, hleft⟩ := saddle_compact_left_ball K hK hne (by
    rintro η (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [hl₁ t ht, hl₂ t ht])
  have hd : DifferentiableOn ℂ f (Metric.ball c s) :=
    fun η hη => (hf η (hleft η hη)).differentiableWithinAt
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hint (g v : ℝ → ℂ) (α β : ℝ) (hg : ∀ t, HasDerivAt g (v t) t)
      (hv : Continuous v) (hm : ∀ t ∈ uIcc α β, g t ∈ Metric.ball c s) :
      (∫ t in α..β, f (g t) * v t) = F (g β) - F (g α) := by
    apply saddle_lift_primitive_integral (fun t ht => hF _ (hm t ht)) hg
    apply ContinuousOn.intervalIntegrable
    exact (hd.continuousOn.comp
      (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn hm).mul
        hv.continuousOn
  have hmem₁ (t : ℝ) (ht : t ∈ uIcc a b) : g₁ t ∈ Metric.ball c s :=
    hball (Or.inl ⟨t, ht, rfl⟩)
  have hmem₂ (t : ℝ) (ht : t ∈ uIcc a b) : g₂ t ∈ Metric.ball c s :=
    hball (Or.inr ⟨t, ht, rfl⟩)
  let D := g₂ a - g₁ a
  let line (u : ℂ) (t : ℝ) : ℂ := u + (t : ℂ) * D
  have hline (u : ℂ) (t : ℝ) : HasDerivAt (line u) D t :=
    by simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const D |>.const_add u
  have hin (u w : ℂ) (hD : w - u = D) (hu : u ∈ Metric.ball c s)
      (hw : w ∈ Metric.ball c s) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      line u t ∈ Metric.ball c s := by
    rw [uIcc_of_le zero_le_one] at ht
    have hh := convex_ball c s hu hw (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel (1 : ℝ) t)
    convert hh using 1
    dsimp only [line]
    rw [← hD]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hab : g₂ b - g₁ b = D := by rw [he₁, he₂]; dsimp [D]; ring
  have hbot := hint (line (g₁ a)) (fun _ => D) 0 1 (hline _) continuous_const
    (hin _ _ rfl (hmem₁ _ left_mem_uIcc) (hmem₂ _ left_mem_uIcc))
  have htop := hint (line (g₁ b)) (fun _ => D) 0 1 (hline _) continuous_const
    (hin _ _ hab (hmem₁ _ right_mem_uIcc) (hmem₂ _ right_mem_uIcc))
  have h0 (u : ℂ) : line u 0 = u := by simp [line]
  have h1 (u w : ℂ) (hD : w - u = D) : line u 1 = w := by simp [line, ← hD]
  rw [h0, h1 _ (g₂ a) rfl] at hbot
  rw [h0, h1 _ (g₂ b) hab] at htop
  have hconn : (∫ t in (0 : ℝ)..1, f (line (g₁ a) t) * D) =
      ∫ t in (0 : ℝ)..1, f (line (g₁ b) t) * D := by
    apply intervalIntegral.integral_congr
    intro t _
    change f (line (g₁ a) t) * D = f (line (g₁ b) t) * D
    rw [show line (g₁ b) t = line (g₁ a) t + P by rw [he₁]; dsimp [line]; ring, hP]
  rw [hint _ _ _ _ hg₁ hv₁ hmem₁, hint _ _ _ _ hg₂ hv₂ hmem₂]
  rw [hbot, htop] at hconn
  linear_combination hconn

private theorem saddle_lift_holomorphic (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (η : ℂ) (hη : η.re < 0) :
    DifferentiableAt ℂ (saddlesLiftWeight (deformWeight bar ε r n y p)) η := by
  have hn : ‖Complex.exp η‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hη
  have hp : (1 + Complex.exp η : ℂ) ≠ -1 := by
    intro he
    have he' : Complex.exp η = -2 := by linear_combination he
    rw [he', norm_neg, Complex.norm_ofNat] at hn
    norm_num at hn
  have hm : (1 + Complex.exp η : ℂ) ≠ 1 := by
    intro he
    exact Complex.exp_ne_zero η (by linear_combination he)
  have he : DifferentiableAt ℂ (fun q : ℂ => 1 + Complex.exp q) η := by fun_prop
  exact ((deformWeight_differentiableAt bar ε r n y p hp hm).comp η he).mul
    (Complex.differentiable_exp η)

/-- The normalized scaled entry can be integrated using any differentiable lift
with increment `2πi` and negative real part on the interval. -/
theorem saddles_scaled_entry_lift (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (g v : ℝ → ℂ) (hg : ∀ t, HasDerivAt g (v t) t) (hv : Continuous v)
    (hleft : ∀ t ∈ Icc (-Real.pi) Real.pi, (g t).re < 0)
    (hend : g Real.pi = g (-Real.pi) + 2 * Real.pi * Complex.I) :
    (scaledDiscreteAiry bar ε r n y p : ℂ) =
      -(Real.sqrt ε.val : ℂ)⁻¹ *
        (∫ t in -Real.pi..Real.pi,
          deformWeight bar ε r n y p (1 + Complex.exp (g t)) *
            (Complex.exp (g t) * v t)) / (2 * Real.pi * Complex.I) := by
  let f := deformWeight bar ε r n y p
  let g₀ (t : ℝ) : ℂ := (Real.log deformCircleRadius : ℝ) + (t : ℂ) * Complex.I
  have hg₀ (t : ℝ) : HasDerivAt g₀ Complex.I t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
        ((Real.log deformCircleRadius : ℝ) : ℂ)
  have hleft₀ (t : ℝ) : (g₀ t).re < 0 := by
    simpa [g₀, Complex.mul_re] using
      Real.log_neg deformCircleRadius_pos deformCircleRadius_lt_one
  have hend₀ : g₀ Real.pi = g₀ (-Real.pi) + 2 * Real.pi * Complex.I := by
    simp only [g₀, Complex.ofReal_neg]
    ring
  have hperiod : Function.Periodic (saddlesLiftWeight f) (2 * Real.pi * Complex.I) := by
    intro η
    rw [saddlesLiftWeight, saddlesLiftWeight, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcompare := saddles_periodic_lift_integral (saddlesLiftWeight f) _
    (saddle_lift_holomorphic bar ε r n y p) hperiod
    g₀ g (fun _ => Complex.I) v (-Real.pi) Real.pi hg₀ hg continuous_const hv
    (fun t _ => hleft₀ t)
    (by simpa only [uIcc_of_le (neg_le_self Real.pi_pos.le)] using hleft) hend₀ hend
  have hExp (t : ℝ) : Complex.exp (g₀ t) = circleMap 0 deformCircleRadius t := by
    dsimp only [g₀]
    rw [Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log deformCircleRadius_pos, circleMap, zero_add]
  have hcircle : (∫ t in -Real.pi..Real.pi, saddlesLiftWeight f (g₀ t) * Complex.I) =
      ∫ t in 0..2 * Real.pi, deformCircleWeight f t := by
    have hper := (deformCircleWeight_periodic f).intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
    rw [← hper]
    apply intervalIntegral.integral_congr
    intro t _
    change saddlesLiftWeight f (g₀ t) * Complex.I = deformCircleWeight f t
    rw [saddlesLiftWeight, hExp, deformCircleWeight]
    rw [show 1 + circleMap 0 deformCircleRadius t = circleMap 1 deformCircleRadius t by
      simp only [circleMap, zero_add], mul_assoc]
  rw [scaledDiscreteAiry_eq_normalized_circle, ← hcircle, hcompare]
  simp only [saddlesLiftWeight, mul_assoc, f]

end KPZDirectedLandscape.KPZFixedPoint
