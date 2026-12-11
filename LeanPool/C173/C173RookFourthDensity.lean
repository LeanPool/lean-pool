/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthRawError
public import LeanPool.C173.C173RookCenteredNormalization
public import LeanPool.C173.C173RookPathSharpOrder
import Mathlib.Tactic.Linarith

/-! # Strong actual fourth density coefficient of the fixed-window pair -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

/-- Center the actual unnormalized fourth coefficient by its expectation
under the actual common harmonic observation. -/
def nativePathFourth {H : ℝ≥0} {K K' : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (S : GibbsQuarticPath P' K' 0 0 T)
    (y : Call34.BrightPath H) : ℝ :=
  let h := observedFourthPure (H := H) R - observedFourthPure (H := H) S
  h y - ∫ z, h z ∂homogeneousObservedLaw (H := H) R

private theorem graph_actual_quotient (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T), R.InitialNoiseIndependent →
      ∀ R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T,
      Integrable (homogeneousObservedWeight (H := H) R u) (homogeneousObservedLaw (H := H) R) →
      let Q := homogeneousObservedLaw (H := H) R
      let f := homogeneousObservedWeight (H := H) R u
      let F := ∫ y, f y ∂Q
      0 < F ∧ homogeneousObservedLaw (H := H) R' = Q.withDensity (fun y ↦ ENNReal.ofReal (f
        y/F)) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T), R.InitialNoiseIndependent →
      ∀ R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T,
      Integrable (homogeneousObservedWeight (H := H) R u) (homogeneousObservedLaw (H := H) R) →
      let Q := homogeneousObservedLaw (H := H) R
      let f := homogeneousObservedWeight (H := H) R u
      let F := ∫ y, f y ∂Q
      0 < F ∧ homogeneousObservedLaw (H := H) R' = Q.withDensity (fun y ↦ ENNReal.ofReal (f y/F))
  rw [hK]
  intro R hiR R' hF
  exact native_homogeneous_observed_quotient (pairSimpleGraph G) hα hκ hT hu R hiR R' hH hF

private theorem real_rn {Y : Type*} [MeasurableSpace Y] {Q M : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) (h₀ : ∀ y, 0 ≤ r y)
    (hQ : M = Q.withDensity (ENNReal.ofReal ∘ r)) :
    (fun y ↦ (M.rnDeriv Q y).toReal) =ᵐ[Q] r := by
  rw [hQ]
  filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
    (ENNReal.measurable_ofReal.comp hr).aemeasurable (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_ne_top),
    Measure.rnDeriv_self Q] with y hy hY
  rw [hy, hY, mul_one]
  exact ENNReal.toReal_ofReal (h₀ y)

private theorem prob_native {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- The actual RN derivative contrast of the native path laws has the
centered fourth coefficient and a uniform order-five L² error. -/
theorem native_path_fourth_density_error
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    MemLp q 2 Q ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (R' : GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
        (S' : GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
      let Q₁ := homogeneousObservedLaw (H := H) R'
      let Q₂ := homogeneousObservedLaw (H := H) S'
      let E := fun y ↦ (Q₁.rnDeriv Q y).toReal-(Q₂.rnDeriv Q y).toReal-u ^ 4 * q y
      MemLp E 2 Q ∧ lpNorm E 2 Q ≤ C * u ^ 5 := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let : IsProbabilityMeasure Q := prob_native R hH
  have hQS := coefficient_common_reference hα hκ hT hH R S hiR hiS
  let q := observedFourthPure (H := H) R-observedFourthPure (H := H) S
  let q₀ := nativePathFourth (H := H) R S
  obtain ⟨hq, a, e, ha, he, hErr⟩ := native_pair_fourth_raw_error hα hκ hT R S hiR hiS hH
  have hq₀ : MemLp q₀ 2 Q := hq.sub (memLp_const _)
  let δ := min 1 (4 * (a + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let C := 6 * e + 2 * a * lpNorm q₀ 2 Q + 8 * a*|∫ y, q y ∂Q|
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) he) (mul_nonneg (mul_nonneg (by norm_num) ha)
        lpNorm_nonneg))
      (mul_nonneg (mul_nonneg (by norm_num) ha) (abs_nonneg _))
  refine ⟨hq₀, δ, C, hδ, hC, ?_⟩
  intro u hu hU R' S'
  have hu₀ : u ≤ 1 := hU.trans (min_le_left _ _)
  have hSmall : a * u ≤ 1/4 := by
    have h := hU.trans (min_le_right (1 : ℝ) (4 * (a + 1))⁻¹)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 4 * (a + 1))] at h
    nlinarith only [h, hu.le]
  let f := homogeneousObservedWeight (H := H) R u
  let g := homogeneousObservedWeight (H := H) S u
  let F := ∫ y, f y ∂Q
  let G := ∫ y, g y ∂Q
  let r (y : Call34.BrightPath H) := f y/F
  let s (y : Call34.BrightPath H) := g y/G
  let Q₁ := homogeneousObservedLaw (H := H) R'
  let Q₂ := homogeneousObservedLaw (H := H) S'
  obtain ⟨⟨hf, hfN⟩, ⟨hg, hgN⟩, hE⟩ := hErr u hu.le hu₀
  obtain ⟨hM, hN⟩ := normalize_fourth_centered hf hg hq hu.le ha he hSmall hfN hgN hE
  have hfI : Integrable f Q := hf.integrable (by norm_num)
  have hgI : Integrable g (homogeneousObservedLaw (H := H) S) := by
    rw [← hQS]
    exact hg.integrable (by norm_num)
  obtain ⟨hF, hLR⟩ := graph_actual_quotient .rook hα hκ hT hu.le hH R hiR R' hfI
  obtain ⟨hG, hLS⟩ := graph_actual_quotient .shrikhande hα hκ hT hu.le hH S hiS S' hgI
  rw [← hQS] at hG hLS
  obtain ⟨hfM, hfPos⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  obtain ⟨hgM, hgPos⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) S u
  have hR : (fun y ↦ (Q₁.rnDeriv Q y).toReal) =ᵐ[Q] r :=
    real_rn (hfM.div_const _) (fun y ↦ div_nonneg (hfPos y) hF.le) hLR
  have hS : (fun y ↦ (Q₂.rnDeriv Q y).toReal) =ᵐ[Q] s :=
    real_rn (hgM.div_const _) (fun y ↦ div_nonneg (hgPos y) hG.le) hLS
  have hAe : (fun y ↦ (Q₁.rnDeriv Q y).toReal-(Q₂.rnDeriv Q y).toReal-u ^ 4 * q₀ y) =ᵐ[Q]
      fun y ↦ r y-s y-u ^ 4 * q₀ y := by
    filter_upwards [hR, hS] with y hr hs
    rw [hr, hs]
  change MemLp ((fun y ↦ (Q₁.rnDeriv Q y).toReal-(Q₂.rnDeriv Q y).toReal-u ^ 4 * q₀ y)) 2 Q ∧
    lpNorm (fun y ↦ (Q₁.rnDeriv Q y).toReal-(Q₂.rnDeriv Q y).toReal-u ^ 4 * q₀ y) 2 Q ≤ C * u ^ 5
  refine ⟨hM.ae_eq hAe.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hAe, toReal_eLpNorm]
  exact hN

end C173.RookPath
