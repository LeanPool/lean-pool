/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30RootLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Hellinger squared with the manuscript convention (no factor 1/2);
the factor 1/4 in the limit comes from differentiating the square root. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace C173.StaticEq30

open Call38 (PairGraph pairStiffness)

/-- Squared L² norms converge when the exact squared L² error tends to zero.
Eventual square integrability is sufficient for the one-sided application. -/
theorem squared_norm_tendsto_of_strong_L2 {I : Type*} {l : Filter I}
    {Q : Measure ℝ} {f : I → ℝ → ℝ} {q : ℝ → ℝ} (hq : MemLp q 2 Q)
    (hf : ∀ᶠ u in l, MemLp (f u) 2 Q)
    (hE : Tendsto (fun u ↦ ∫ y, (f u y - q y) ^ 2 ∂Q) l (𝓝 0)) :
    Tendsto (fun u ↦ ∫ y, (f u y) ^ 2 ∂Q) l (𝓝 (∫ y, (q y) ^ 2 ∂Q)) := by
  let Sq (g : ℝ → ℝ) := ∫ y, (g y) ^ 2 ∂Q
  have hSq (g : ℝ → ℝ) : 0 ≤ Sq g := integral_nonneg fun _ ↦ sq_nonneg _
  have hBound : ∀ᶠ u in l, dist (Real.sqrt (Sq (f u))) (Real.sqrt (Sq q)) ≤
      Real.sqrt (Sq (f u-q)) := by
    filter_upwards [hf] with u hu
    have hd := dist_norm_norm_le (hu.toLp (f u)) (hq.toLp q)
    rw [← hu.toLp_sub hq] at hd
    simp only [Lp.norm_toLp, C173.eLpNorm_two_eq_sqrt_integral_sq hu,
      C173.eLpNorm_two_eq_sqrt_integral_sq hq, C173.eLpNorm_two_eq_sqrt_integral_sq (hu.sub hq),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
    exact hd
  have huv : Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 0) := by
    have hT := (Real.continuous_sqrt.tendsto 0).comp hE
    change Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 (Real.sqrt 0)) at hT
    rw [Real.sqrt_zero] at hT
    exact hT
  have ht : Tendsto (fun u ↦ Real.sqrt (Sq (f u))) l (𝓝 (Real.sqrt (Sq q))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huv
      (Eventually.of_forall fun _ ↦ dist_nonneg) hBound
  simpa only [Real.sq_sqrt (hSq _)] using ht.pow 2

private theorem sqrt_ratio_chart (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ →
      MemLp (fun y ↦ Real.sqrt (exactStaticScalarRatio G α κ T u y)) 2
        (gaussianReal 0 (Real.toNNReal (16 * T/α))) := by
  obtain ⟨δ, _, hδ, _, h⟩ := normalized_scalar_quotient_first_order G hα hκ hT 1 (by decide)
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  have hQ : observedReference G α κ T = Q := observedReference_eq_gaussian G hα hκ hT
  refine ⟨δ, hδ, ?_⟩
  intro u hu hU
  let r := exactStaticScalarRatio G α κ T u
  have hrm : Measurable r := normalized_scalar_quotient_measurable G α κ T u
  have hn (y : ℝ) : 0 ≤ r y := normalized_scalar_quotient_nonneg G α κ T u y
  have ha := (h u hu hU).1
  rw [Nat.cast_one, hQ] at ha
  have hi : Integrable (fun y ↦ r y-1) Q := memLp_one_iff_integrable.mp ha
  have hj : Integrable r Q := by
    have ht := hi.add (integrable_const (1 : ℝ))
    have he : ((fun y ↦ r y-1) + (fun _ ↦ 1)) = r := by
      funext y
      exact sub_add_cancel _ _
    rw [he] at ht
    exact ht
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp
    hrm).aestronglyMeasurable).2
  change Integrable (fun y ↦ (Real.sqrt (r y)) ^ 2) Q
  simpa only [Real.sq_sqrt (hn _)] using hj

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The exact right limit of the stationary root-square divergence divided by
the eighth coupling power, in the common physical harmonic reference law. -/
theorem native_static_squared_hellinger_limit {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
    Tendsto (fun u ↦ (∫ y, (Real.sqrt (exactStaticScalarRatio .rook α κ T u y)-
      Real.sqrt (exactStaticScalarRatio .shrikhande α κ T u y)) ^ 2 ∂Q) / u ^ 8)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 ((∫ y, (nativeCenteredFourth α κ T y) ^ 2 ∂Q)/4)) := by
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  let r := exactStaticScalarRatio .rook α κ T
  let s := exactStaticScalarRatio .shrikhande α κ T
  let q := nativeCenteredFourth α κ T
  let f (u y : ℝ) := (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))
  obtain ⟨δR, hδR, hR⟩ := sqrt_ratio_chart .rook hα hκ hT
  obtain ⟨δS, hδS, hS⟩ := sqrt_ratio_chart .shrikhande hα hκ hT
  have hf : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, MemLp (f u) 2 Q := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds (lt_min hδR hδS)).filter_mono nhdsWithin_le_nhds] with u hu hsmall
    have hp : 0 < u := hu
    exact ((hR u hp.le (hsmall.trans (min_le_left _ _))).sub
      (hS u hp.le (hsmall.trans (min_le_right _ _)))).const_mul _
  have hq : MemLp (fun y ↦ q y/2) 2 Q := by
    have h := (nativeCenteredFourth_memLp α κ T).const_mul (2 : ℝ)⁻¹
    change MemLp (fun y ↦ (2 : ℝ)⁻¹ * q y) 2 Q at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  have ht := squared_norm_tendsto_of_strong_L2 hq hf
    (native_static_root_L2 hα hκ hT R S hiR hiS hH)
  have hqscale : (∫ y, (q y/2) ^ 2 ∂Q) = (∫ y, (q y) ^ 2 ∂Q)/4 := by
    simp only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, integral_div]
  rw [hqscale] at ht
  apply ht.congr'
  filter_upwards [] with u
  change (∫ y, (((u ^ 4)⁻¹) * (Real.sqrt (r u y)-Real.sqrt (s u y))) ^ 2 ∂Q) =
    (∫ y, (Real.sqrt (r u y)-Real.sqrt (s u y)) ^ 2 ∂Q) / u ^ 8
  have hpow : ((u ^ 4)⁻¹) ^ 2 = (u ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  simp only [mul_pow, hpow, integral_const_mul, div_eq_mul_inv, mul_comm]

end C173.StaticEq30
