/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30StrongContrast
public import LeanPool.C173.C173RootContrastTransfer
public import LeanPool.C173.C173RootContrastTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Right small-coupling root contrast on the literal pair of scalar
Gibbs likelihoods. The analytic transfer is seated with native bounds. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace C173.StaticEq30

open Call38 (PairGraph pairStiffness)

/-- The exact normalized time-zero quotient at the physical scalar
readout, with one graph-dependent Gibbs denominator. -/
def exactStaticScalarRatio (G : PairGraph) (α κ T u y : ℝ) : ℝ :=
  (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
    gibbsDenominator G α κ T u

private theorem L2_sq_linear_to_zero {Q : Measure ℝ} {f : ℝ → ℝ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ u, 0 < u → u ≤ δ →
      MemLp (f u) 2 Q ∧ eLpNorm (f u) 2 Q ≤ ENNReal.ofReal (C * u)) :
    Tendsto (fun u ↦ ∫ y, (f u y) ^ 2 ∂Q) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hId : Tendsto (fun u : ℝ ↦ u) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (fun u : ℝ ↦ (C * u) ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul hId).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hU hsmall
  have hu : 0 < u := hU
  obtain ⟨hf, hb⟩ := h u hu hsmall
  have hI : 0 ≤ ∫ y, (f u y) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  rw [C173.eLpNorm_two_eq_sqrt_integral_sq hf] at hb
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (mul_nonneg hC hu.le)] at he
  calc
    _ = (Real.sqrt (∫ y, (f u y) ^ 2 ∂Q)) ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The actual stationary square-root likelihood contrast has the strong
right L² limit at order four, with half the native centered coefficient.
The root transfer does not demand a negative-coupling moment. -/
theorem native_static_root_L2 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
    Tendsto (fun u ↦ ∫ y, ((u ^ 4)⁻¹ * (Real.sqrt (exactStaticScalarRatio .rook α κ T u y)-
      Real.sqrt (exactStaticScalarRatio .shrikhande α κ T u y))-nativeCenteredFourth α κ T
        y/2) ^ 2 ∂Q)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let Q := gaussianReal 0 (Real.toNNReal (16 * T/α))
  let r := exactStaticScalarRatio .rook α κ T
  let s := exactStaticScalarRatio .shrikhande α κ T
  let q := nativeCenteredFourth α κ T
  obtain ⟨δ, C, hδ, hC, hStrong⟩ := native_normalized_static_contrast_l2_error hα hκ hT R S
    hiR hiS hH
  let t (u : ℝ) : ℝ := if 0 < u ∧ u ≤ δ then (u ^ 4)⁻¹ else 0
  have hchart : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < u ∧ u ≤ δ := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hU
    exact ⟨hu, hU⟩
  have ht : t =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] fun u ↦ (u ^ 4)⁻¹ := by
    filter_upwards [hchart] with u hu
    exact ite_eq_left hu
  have hqr : observedReference .rook α κ T = Q := observedReference_eq_gaussian .rook hα hκ hT
  have hqs : observedReference .shrikhande α κ T = Q := observedReference_eq_gaussian
    .shrikhande hα hκ hT
  have hrm : ∀ u, Measurable (r u) := normalized_scalar_quotient_measurable .rook α κ T
  have hsm : ∀ u, Measurable (s u) := normalized_scalar_quotient_measurable .shrikhande α κ T
  have hnon : ∀ u, ∀ᵐ y ∂Q, 0 ≤ r u y ∧ 0 ≤ s u y := fun u ↦
    Eventually.of_forall fun y ↦ ⟨normalized_scalar_quotient_nonneg .rook α κ T u y,
      normalized_scalar_quotient_nonneg .shrikhande α κ T u y⟩
  have hq : MemLp q 2 Q := nativeCenteredFourth_memLp α κ T
  have hr1 : TendstoInMeasure Q r (𝓝[Set.Ioi (0 : ℝ)] 0) (fun _ ↦ 1) := by
    rw [← hqr]
    exact normalized_scalar_quotient_tendstoInMeasure .rook hα hκ hT
  have hs1 : TendstoInMeasure Q s (𝓝[Set.Ioi (0 : ℝ)] 0) (fun _ ↦ 1) := by
    rw [← hqs]
    exact normalized_scalar_quotient_tendstoInMeasure .shrikhande hα hκ hT
  have hD (u : ℝ) : MemLp (fun y ↦ t u * (r u y-s u y)-q y) 2 Q := by
    by_cases hu : 0 < u ∧ u ≤ δ
    · rw [show t u = (u ^ 4)⁻¹ from ite_eq_left hu]
      exact (hStrong u hu.1 hu.2).1
    · rw [show t u = 0 from ite_eq_right hu]
      simp only [zero_mul, zero_sub]
      change MemLp (-q) 2 Q
      exact hq.neg
  have hE : Tendsto (fun u ↦ ∫ y, ((u ^ 4)⁻¹ * (r u y-s u y)-q y) ^ 2 ∂Q)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := L2_sq_linear_to_zero hδ hC hStrong
  have heq : (fun u ↦ ∫ y, ((u ^ 4)⁻¹ * (r u y-s u y)-q y) ^ 2 ∂Q) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun u ↦ ∫ y, (t u * (r u y-s u y)-q y) ^ 2 ∂Q) := by
    filter_upwards [ht] with u hu
    rw [hu]
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hLp⟩ := normalized_scalar_quotient_first_order .rook hα hκ hT 10
    (by decide)
  have hR10 : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      eLpNorm (fun y ↦ r u y-1) 10 Q ≤ ENNReal.ofReal (C₁ * u) := by
    rw [← hqr]
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds hδ₁).filter_mono nhdsWithin_le_nhds] with u hu hU
    have hu' : 0 < u := hu
    have h10 := (hLp u hu'.le hU).2
    norm_num only [Nat.cast_ofNat] at h10
    exact h10
  have hTail := C173.root_contrast_tail_tendsto (f := r) (g := s) 4 10 (by decide) hC₁ hR10
  have hTE : (fun u ↦ ((u ^ 4)⁻¹) ^ 2 * (Q {y | r u y < 1/2 ∧ s u y < 1/2}).toReal)
    =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun u ↦ (t u) ^ 2 * (Q {y | r u y < 1/2 ∧ s u y < 1/2}).toReal) := by
    filter_upwards [ht] with u hu
    rw [hu]
  have result := (C173.root_contrast_sq_integral_tendsto hrm hsm hnon hq hr1 hs1 hD
    (hE.congr' heq) (hTail.congr' hTE)).2
  apply result.congr'
  filter_upwards [ht] with u hu
  change (∫ y, (t u * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2) ^ 2 ∂Q) =
    ∫ y, ((u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2) ^ 2 ∂Q
  rw [hu]

end C173.StaticEq30
