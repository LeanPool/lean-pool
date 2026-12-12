/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeT5StrongVector
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Strong fourth contrast in the actual common-reference Hilbert space -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace C173.Call47
open Pathwise Hierarchy RookPath
open Call38 (pairStiffness)

private theorem nativeLp_tendsto_of_integral_sq {Y T : Type*} [MeasurableSpace Y]
    {Q : Measure Y} {l : Filter T} {a : T → Lp ℝ 2 Q} {b : Lp ℝ 2 Q}
    {e : T → Y → ℝ}
    (hRep : ∀ᶠ t in l, (a t - b : Lp ℝ 2 Q) =ᵐ[Q] e t)
    (hLim : Tendsto (fun t ↦ ∫ y, (e t y) ^ 2 ∂Q) l (𝓝 0)) :
    Tendsto a l (𝓝 b) := by
  have he : ∀ᶠ t in l, (∫ y, (e t y) ^ 2 ∂Q) = ‖a t-b‖^2 := by
    filter_upwards [hRep] with t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with i hi
    change (e t i) ^ 2 = ⟪(a t-b) i, (a t-b) i⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hi, Real.norm_eq_abs, sq_abs]
  have hs : Tendsto (fun t ↦ ‖a t-b‖^2) l (𝓝 0) := hLim.congr' he
  have hN := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  apply tendsto_iff_norm_sub_tendsto_zero.2
  change Tendsto (fun t ↦ Real.sqrt (‖a t-b‖^2)) l (𝓝 (Real.sqrt 0)) at hN
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hN

/-- The actual T5 coefficient lifts to strong convergence in the original
B6 Hilbert space for its nonnegative original RN root representatives.
In particular the limit is the same physical (q_4/2), not an arbitrary
vector with T5's norm. RN seating premises are exactly those provided
by unrestricted B5 and the common-law isometry. -/
theorem nativeProfile_B6_T5_strong_fourth_join {Ω Ω' X X' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X']
    {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
      [IsProbabilityMeasure M']
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    ∀ (f g : ℝ → Lp ℝ 2 Q),
      (∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0,
        (positiveWindowLawFamily Q R' u).rnDeriv Q =ᵐ[Q] (fun y ↦ ENNReal.ofReal ((f u y) ^ 2)) ∧
          ∀ᵐ y ∂Q, 0 ≤ f u y) →
      (∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0,
        (positiveWindowLawFamily Q S' u).rnDeriv Q =ᵐ[Q] (fun y ↦ ENNReal.ofReal ((g u y) ^ 2)) ∧
          ∀ᵐ y ∂Q, 0 ≤ g u y) →
      ∃ hq : MemLp q 2 Q,
        Tendsto (fun u ↦ (u ^ 4)⁻¹ • (f u-g u)) (𝓝[Set.Ioi (0 : ℝ)] 0)
          (𝓝 ((1/2 : ℝ) • hq.toLp q)) := by
  let Q := homogeneousObservedLaw (H := H) R
  let q := nativePathFourth (H := H) R S
  let r (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q R' u).rnDeriv Q y).toReal
  let s (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q S' u).rnDeriv Q y).toReal
  let e (u : ℝ) (y : Call34.BrightPath H) := (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2
  dsimp only
  intro f g hf hg
  obtain ⟨hq, _, hLim⟩ := native_profile_strong_unshifted_fourth_contrast
    hα hκ hT R S hiR hiS hH R' S'
  refine ⟨hq, nativeLp_tendsto_of_integral_sq ?_ hLim⟩
  filter_upwards [hf, hg] with u hu h'u
  filter_upwards [hu.1, hu.2, h'u.1, h'u.2, Lp.coeFn_sub (f u) (g u),
    Lp.coeFn_smul ((u ^ 4)⁻¹) (f u-g u), Lp.coeFn_smul (1/2 : ℝ) (hq.toLp q), hq.coeFn_toLp,
    Lp.coeFn_sub ((u ^ 4)⁻¹ • (f u-g u)) ((1/2 : ℝ) • hq.toLp q)] with y hR hFp hS hGp hDiff
      hScale hQ hQ' hSub
  change (((u ^ 4)⁻¹ • (f u-g u)) - (1/2 : ℝ) • hq.toLp q) y = e u y
  change (((u ^ 4)⁻¹ • (f u-g u)) - (1/2 : ℝ) • hq.toLp q) y =
    ((u ^ 4)⁻¹ • (f u-g u)) y - ((1/2 : ℝ) • hq.toLp q) y at hSub
  change ((u ^ 4)⁻¹ • (f u-g u)) y = (u ^ 4)⁻¹ * (f u-g u) y at hScale
  change ((1/2 : ℝ) • hq.toLp q) y = (1/2) * hq.toLp q y at hQ
  change (f u-g u) y = f u y-g u y at hDiff
  rw [hSub, hScale, hQ, hQ', hDiff]
  unfold e r s
  rw [hR, hS, ENNReal.toReal_ofReal (sq_nonneg (f u y)), ENNReal.toReal_ofReal (sq_nonneg (g u y)),
    Real.sqrt_sq hFp, Real.sqrt_sq hGp]
  ring

end C173.Call47
