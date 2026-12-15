/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringExactBulkE6
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Plain Bulk Pairing -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity

theorem spring_plain_kernel_continuous (α k : ℝ) :
    Continuous (fun r => C173.SpringProfile.twoTimeKernel α r k) := by
  have E (x : ℝ) : Continuous (fun r => C173.SpringProfile.darkMode α r x) := by
    unfold C173.SpringProfile.darkMode
    exact (Real.continuous_exp.comp (continuous_id.const_mul (-2 * x))).const_mul (((x + α)/x) ^ 2)
  exact ((E (α + 4 * k)).const_mul 6).fun_add ((E (α + 8 * k)).const_mul 9)

/-- The second Wick allocation is genuinely equal to the first on the
whole original window, yielding the full factor 8 from 4+4. -/
theorem spring_two_time_plain_bump_allocations {α k τ : ℝ}
    (h₁ h₂ : ℝ → ℝ) (c₁ : Continuous h₁) (c₂ : Continuous h₂) :
    let ν := physicalSpringTimeSquare τ
    let d (z : ℝ × ℝ) := C173.SpringProfile.twoTimeKernel α |z.1-z.2| k
    (∫ z, 4 * (h₁ z.1 ^ 2 * h₂ z.2 ^ 2 + h₁ z.2 ^ 2 * h₂ z.1 ^ 2) * d z ∂ν) =
      8*∫ z, h₁ z.1 ^ 2 * h₂ z.2 ^ 2 * d z ∂ν := by
  let ν := physicalSpringTimeSquare τ
  let d (z : ℝ × ℝ) := C173.SpringProfile.twoTimeKernel α |z.1-z.2| k
  let f (z : ℝ × ℝ) := h₁ z.1 ^ 2 * h₂ z.2 ^ 2 * d z
  let g (z : ℝ × ℝ) := h₁ z.2 ^ 2 * h₂ z.1 ^ 2 * d z
  have hc : Continuous d :=
    (spring_plain_kernel_continuous α k).comp (continuous_fst.sub continuous_snd).abs
  have fc : Continuous f := (((c₁.comp continuous_fst).pow 2).mul ((c₂.comp
    continuous_snd).pow 2)).mul hc
  have gc : Continuous g := (((c₁.comp continuous_snd).pow 2).mul ((c₂.comp
    continuous_fst).pow 2)).mul hc
  have fi : Integrable f ν := fc.continuousOn.integrableOn_compact (isCompact_Icc.prod
    isCompact_Icc)
  have gi : Integrable g ν := gc.continuousOn.integrableOn_compact (isCompact_Icc.prod
    isCompact_Icc)
  have he : (∫ z, g z ∂ν) = ∫ z, f z ∂ν := by
    calc
      _ = ∫ z, f z.swap ∂ν := by
        apply integral_congr_ae
        filter_upwards with z
        change h₁ z.2 ^ 2 * h₂ z.1 ^ 2 * d z = h₁ z.2 ^ 2 * h₂ z.1 ^ 2 * d z.swap
        have hz : d z = d z.swap := by
          dsimp [d]
          rw [abs_sub_comm z.1 z.2]
        rw [hz]
      _ = _ := (physical_spring_time_square_swap τ).integral_comp
        (MeasurableEquiv.prodComm.measurableEmbedding) f
  change (∫ z, 4 * (h₁ z.1 ^ 2 * h₂ z.2 ^ 2 + h₁ z.2 ^ 2 * h₂ z.1 ^ 2) * d z ∂ν) = _
  have E : (∫ z, 4 * (h₁ z.1 ^ 2 * h₂ z.2 ^ 2 + h₁ z.2 ^ 2 * h₂ z.1 ^ 2) * d z ∂ν) =
      ∫ z, 4 * (f z + g z) ∂ν := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [f, g]
    ring
  have E' : (∫ z, f z + g z ∂ν) = (∫ z, f z ∂ν)+∫ z, g z ∂ν := integral_add fi gi
  rw [E, integral_const_mul, E', he]
  ring

/-- True two-time E6 contraction for the original quartic-quadratic
paired term of (38), under the stated joint integrability. This proves
the literal 18/16^4 coefficient on the true harmonic observed law; it
does not identify unrelated remaining B5/E2 score terms. -/
theorem actual_original_two_time_plain_kernel_pairing
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ k T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (hInt :
      let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
      let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
      let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
      let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
      let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
      Integrable (fun p : Ω × (ℝ × ℝ) => W p.1 * ((Y (R p.2.1) p.1) ^ 2 * (Y (R p.2.2) p.1) ^ 2*
        C173.SpringProfile.twoTimeKernel α |p.2.1-p.2.2| k))
        (P.prod (physicalSpringTimeSquare H))) :
    let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
    let ν := physicalSpringTimeSquare H
    (9/(4 * (16 : ℝ) ^ 4)) * (∫ w, W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2*
      C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν) := by
  let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
  let ν := physicalSpringTimeSquare H
  let d (z : ℝ × ℝ) := C173.SpringProfile.twoTimeKernel α |z.1-z.2| k
  let f (w : Ω) (z : ℝ × ℝ) := W w * ((Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2 * d z)
  let h₁ := brightBridgeCovariance α T a b c
  let h₂ := brightBridgeCovariance α T p q r
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc 0 (H : ℝ) ×ˢ Icc 0 (H : ℝ)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hInt' : Integrable (Function.uncurry f) (P.prod ν) := hInt
  have hF := integral_integral_swap hInt'
  have e : (∫ z, ∫ w, f w z ∂P ∂ν) =
      ∫ z : ℝ × ℝ, 4 * (h₁ z.1 ^ 2 * h₂ z.2 ^ 2 + h₁ z.2 ^ 2 * h₂ z.1 ^ 2) * d z ∂ν := by
    apply integral_congr_ae
    have μ : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) (H : ℝ) ×ˢ Icc (0 : ℝ) (H : ℝ) :=
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [μ] with z hz
    have e₁ : ((R z.1 : Horizon (H : ℝ)) : ℝ) = z.1 := by
      unfold R
      rw [projIcc_of_mem H.coe_nonneg hz.1]
    have e₂ : ((R z.2 : Horizon (H : ℝ)) : ℝ) = z.2 := by
      unfold R
      rw [projIcc_of_mem H.coe_nonneg hz.2]
    have Q := actual_original_harmonic_bridge_pair G h16 hα hκ hT path hind hH
      a b c p q r (R z.1) (R z.2) hab hbc hsep hpq hqr
    change (∫ w, W w * (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2 ∂P) =
      4 * (h₁ (R z.1) ^ 2 * h₂ (R z.2) ^ 2 + h₁ (R z.2) ^ 2 * h₂ (R z.1) ^ 2) at Q
    rw [e₁, e₂] at Q
    calc
      (∫ w, f w z ∂P) =
        ∫ w, (W w * (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2) * d z ∂P := by
          apply integral_congr_ae
          filter_upwards with w
          dsimp only [f]
          ring
      _ = _ := by rw [integral_mul_const, Q]
  have hOuter :
      (∫ w, W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2 * d z ∂ν) ∂P)
        = ∫ w, ∫ z, f w z ∂ν ∂P := by
    apply integral_congr_ae
    filter_upwards with w
    exact (integral_const_mul (W w) _).symm
  change (9/(4 * (16 : ℝ) ^ 4)) * (∫ w, W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2*
    (Y (R z.2) w) ^ 2 * d z ∂ν) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2 * d z ∂ν)
  rw [hOuter, hF, e, spring_two_time_plain_bump_allocations (α := α) (k := k) h₁ h₂
    (bright_bridge_covariance_continuous _ _ _ _ _) (bright_bridge_covariance_continuous _ _ _ _ _)]
  ring

/-- Native original (38) surviving term has the exact E6 pairing, with
joint integrability proved from the true stationary Gaussian marginal
and compact physical clock. Not a readback of the discarded score terms. -/
theorem actual_original_two_time_plain_kernel_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ k T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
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
    Integrable (fun w => W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2*
      C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν)) P ∧
    (9/(4 * (16 : ℝ) ^ 4)) * (∫ w, W w * (∫ z : ℝ × ℝ, (Y (R z.1) w) ^ 2 * (Y (R z.2) w) ^ 2*
      C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν) := by
  let Y (s : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) s
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let ν := physicalSpringTimeSquare H
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc 0 (H : ℝ) ×ˢ Icc 0 (H : ℝ)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let R (z : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg z
  let D (z : ℝ × ℝ) := C173.SpringProfile.twoTimeKernel α |z.1-z.2| k
  have hR : Continuous R := continuous_projIcc
  have hD : Continuous D :=
    (spring_plain_kernel_continuous α k).comp (continuous_fst.sub continuous_snd).abs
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
  have hAssoc : Integrable (fun z : Ω × (ℝ × ℝ) =>
      W z.1 * ((Y (R z.2.1) z.1) ^ 2 * (Y (R z.2.2) z.1) ^ 2 * D z.2)) (P.prod ν) := by
    refine int.congr ?_
    filter_upwards with z
    exact mul_assoc _ _ _
  refine ⟨hAssoc.integral_prod_left.congr ?_, ?_⟩
  · filter_upwards with w
    exact integral_const_mul (W w) _
  · exact actual_original_two_time_plain_kernel_pairing (k := k) G h16 hα hκ hT path
      hind hH a b c p q r hab hbc hsep hpq hqr hAssoc


end C173.SpringBridge
