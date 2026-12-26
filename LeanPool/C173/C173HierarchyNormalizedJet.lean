/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyFinal
public import LeanPool.C173.C173HierarchyGeometricNormalization
import Mathlib.Tactic.Linarith

/-! # A common finite normalized Taylor approximant for the original graph laws -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace C173.Hierarchy
open Pathwise RootDensity Call04

variable {U V Ω Ω' X : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {P' : Measure Ω'} {M : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]

/-- Finite conditional polynomial of the literal physical action at order m. -/
def observedActionPolynomial {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (m : ℕ) (u : ℝ) (y : Call34.BrightPath H) : ℝ :=
  ∫ x, physicalActionJet m
    (physicalActionA K T H (extendPath H.coe_nonneg x))
    (physicalActionB T H (extendPath H.coe_nonneg x)) u
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y

/-- Finite geometric normalization of the conditional polynomial with its
actual scalar integral on the native harmonic reference. -/
def normalizedObservedPolynomial {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (m : ℕ) (u : ℝ) (y : Call34.BrightPath H) : ℝ :=
  inverseJet m (∫ z, observedActionPolynomial R m u z ∂homogeneousObservedLaw (H := H) R) *
    observedActionPolynomial R m u y

/-- Both native graphs have the same finite normalized approximation, at
every scalar sample and coupling, through the frozen order w+1. -/
theorem native_regular_hierarchy_normalized_jet_equal {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) :
    normalizedObservedPolynomial (H := H) R (w + 1) u = normalizedObservedPolynomial S (w +
      1) u := by
  have hQ : homogeneousObservedLaw (H := H) R = homogeneousObservedLaw S :=
    native_harmonic_observation_law_eq G G' hSize hα hκ hκ hT R S hiR hiS hH
  have hJ : observedActionPolynomial (H := H) R (w + 1) u = observedActionPolynomial S (w + 1) u :=
    funext (fun y ↦ native_regular_hierarchy_observed_jet_cancel hw G G' hd hd' hSize ha hα
      hκ hT R S hiR hiS hH y u)
  unfold normalizedObservedPolynomial
  simp only [hQ, hJ]

private theorem finite_ofReal_bound {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {f : Y → ℝ} {C : ℝ≥0∞} (hC : C < ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h : eLpNorm f 2 Q ≤ ENNReal.ofReal t * C) :
    MemLp f 2 Q ∧ lpNorm f 2 Q ≤ t * C.toReal := by
  have hfin : ENNReal.ofReal t * C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).2 (h.trans_lt hfin), ?_⟩
  rw [← toReal_eLpNorm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono hfin.ne h

/-- The normalized finite geometric approximation of any order m has genuine
strong right Taylor remainder on the actual observed Radon–Nikodym law. -/
theorem native_normalized_polynomial_error (G : SimpleGraph U) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (m : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ (target : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T),
      let Q := homogeneousObservedLaw (H := H) R
      let Q' := homogeneousObservedLaw (H := H) target
      let F := fun y ↦ (Q'.rnDeriv Q y).toReal - normalizedObservedPolynomial (H := H) R m u y
      MemLp F 2 Q ∧ lpNorm F 2 Q ≤ C * u ^ (m + 1) := by
  let Q := homogeneousObservedLaw (H := H) R
  let : IsProbabilityMeasure Q := by
    let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
      (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
        hH))).2 inferInstance
    have hm : Measurable (Call34.observe (ι := U) (H := (H : ℝ))) :=
      (ContinuousMap.continuous_postcomp _).measurable
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨A, hA, hnear⟩ := native_observedWeight_near_one G hα hκ hT R hiR hH 2 (by decide)
  obtain ⟨B, hB, hjet⟩ := hierarchy_harmonic_observed_action_jet_error G hα hκ hT R hiR hH m
    2 (by decide)
  let c := A.toReal
  let e := B.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  let δ := min 1 (2 * (c + e + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, 10 * e + 4 * (c + e) ^ (m + 1), hδ, by positivity, ?_⟩
  intro u hu huδ target
  dsimp only
  have hu₁ : u ≤ 1 := huδ.trans (min_le_left _ _)
  have huul : u ≤ (2 * (c + e + 1))⁻¹ := huδ.trans (min_le_right _ _)
  have hsmall : (c + e) * u ≤ 1/2 := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * (c + e + 1))] at huul
    nlinarith only [huul, hu.le]
  let f := homogeneousObservedWeight (H := H) R u
  let j := observedActionPolynomial (H := H) R m u
  have hb₀ : eLpNorm (f-1) 2 Q ≤ ENNReal.ofReal u * A := hnear u hu.le hu₁
  have hb₁ : eLpNorm (f-j) 2 Q ≤ ENNReal.ofReal (u ^ (m + 1)) * B := hjet u hu.le hu₁
  obtain ⟨hf₀, hn⟩ := finite_ofReal_bound hA hu.le hb₀
  obtain ⟨hj₀, hrest⟩ := finite_ofReal_bound hB (pow_nonneg hu.le (m + 1)) hb₁
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) 2 Q := memLp_const 1
  have hf : MemLp f 2 Q := by simpa only [sub_add_cancel] using hf₀.add hOne
  have hj : MemLp j 2 Q := by simpa only [sub_sub_cancel] using hf.sub hj₀
  have hNorm₀ : lpNorm (f-1) 2 Q ≤ c * u := by simpa only [c, mul_comm] using hn
  have hNorm₁ : lpNorm (f-j) 2 Q ≤ e * u ^ (m + 1) := by simpa only [e, mul_comm] using hrest
  obtain ⟨hMem, hNorm⟩ := finite_geometric_quotient_error m hf hj hc he hu.le hu₁ hsmall
    hNorm₀ hNorm₁
  let F := ∫ y, f y ∂Q
  let Q' := homogeneousObservedLaw (H := H) target
  let q := normalizedObservedPolynomial (H := H) R m u
  obtain ⟨hF, hLaw⟩ := native_homogeneous_observed_quotient G hα hκ hT hu.le R hiR target hH
    (hf.integrable (by norm_num))
  have hLaw' : Q' = Q.withDensity (ENNReal.ofReal ∘ fun y ↦ f y/F) := hLaw
  obtain ⟨hfM, hfp⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  have hm : Measurable (ENNReal.ofReal ∘ fun y ↦ f y/F) :=
    ENNReal.measurable_ofReal.comp (hfM.div_const _)
  have hAe : (fun y ↦ (Q'.rnDeriv Q y).toReal - q y) =ᵐ[Q] fun y ↦ f y/F-q y := by
    rw [hLaw']
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
      hm.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
        Measure.rnDeriv_self Q] with y hy hY
    rw [hy, hY, mul_one]
    change (ENNReal.ofReal (f y/F)).toReal - q y = _
    rw [ENNReal.toReal_ofReal (div_nonneg (hfp y) hF.le)]
  refine ⟨hMem.ae_eq hAe.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hAe, toReal_eLpNorm]
  exact hNorm

end C173.Hierarchy
