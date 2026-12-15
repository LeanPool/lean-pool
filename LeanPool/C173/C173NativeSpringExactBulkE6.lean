/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualFubiniMoments

/-! # C173 Native Spring Exact Bulk E6 -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity

/-- Native original (38) surviving term has the exact E6 pairing, with
joint integrability proved from the true stationary Gaussian marginal
and compact physical clock. Not a readback of the discarded score terms. -/
theorem actual_original_two_time_spring_E6_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
    let ν := physicalSpringTimeSquare H
    (9/(4 * (16 : ℝ) ^ 4)) * (∫ w, W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2*
      deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν) := by
  let ν := physicalSpringTimeSquare H
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc 0 (H : ℝ) ×ˢ Icc 0 (H : ℝ)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
  let D (z : ℝ × ℝ) := deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ
  have hR : Continuous R := continuous_projIcc
  have hD : Continuous D :=
    (spring_two_time_derivative_continuous α κ hα hκ).comp (continuous_fst.sub continuous_snd).abs
  have raw := actual_bright_bridge_joint_monomial_integrable G h16 hα hκ hT path hind hH
    a b c p q r (ν := ν) (fun z : ℝ × ℝ => R z.1) (fun z : ℝ × ℝ => R z.2)
    (hR.comp continuous_fst).measurable (hR.comp continuous_snd).measurable 2 2
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 (H : ℝ) ×ˢ Icc 0 (H : ℝ))).exists_bound_of_continuousOn hD.continuousOn
  have hν : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) (H : ℝ) ×ˢ Icc (0 : ℝ) (H : ℝ) :=
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hAe : ∀ᵐ z : Ω × (ℝ × ℝ) ∂P.prod ν, ‖D z.2‖ ≤ M :=
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (hν.mono fun z hz => hM z hz)
  have int := raw.mul_bdd (hD.measurable.comp measurable_snd).aestronglyMeasurable hAe
  refine actual_original_two_time_spring_E6 G h16 hα hκ hT path hind hH a b c p q r
    hab hbc hsep hpq hqr ?_
  refine int.congr ?_
  filter_upwards with z
  exact mul_assoc _ _ _

end C173.SpringBridge
