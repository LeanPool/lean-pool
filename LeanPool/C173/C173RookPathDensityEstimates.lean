/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyNormalize
public import LeanPool.C173.C173HierarchyObservedLikelihood
public import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Density estimates for native observed path laws -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {M : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure M]

/-- The harmonic observed path law is a probability measure on a positive window. -/
theorem harmonic_path_probability {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private theorem harmonic_path_rn_near_one (G : SimpleGraph Site) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    (p : ℕ) (hp : p ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T,
      let Q := homogeneousObservedLaw (H := H) R
      let Q' := homogeneousObservedLaw (H := H) R'
      eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  obtain ⟨A, hA, hE⟩ := native_observedWeight_near_one G hα hκ hT R hiR hH p hp
  let a := A.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let δ := min 1 (2 * (a + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, 4 * a, hδ, by positivity, ?_⟩
  intro u hu hU R'
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let Q' := homogeneousObservedLaw (H := H) R'
  let : IsProbabilityMeasure Q := harmonic_path_probability R hH
  let f := homogeneousObservedWeight (H := H) R u
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hu₁ : u ≤ 1 := hU.trans (min_le_left _ _)
  have he : eLpNorm (f-1) p Q ≤ ENNReal.ofReal u * A := hE u hu.le hu₁
  have hfin : ENNReal.ofReal u * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  have heM : MemLp (f-1) p Q := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hp)]
    exact he.trans_lt hfin
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) p Q := memLp_const 1
  have hf : MemLp f p Q := by simpa only [sub_add_cancel] using heM.add hOne
  have heN : lpNorm (f-1) p Q ≤ a * u := by
    rw [← toReal_eLpNorm]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le, a, mul_comm] using
      ENNReal.toReal_mono hfin.ne he
  have hsmall : a * u ≤ 1/2 := by
    have hh := hU.trans (min_le_right (1 : ℝ) (2 * (a + 1))⁻¹)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * (a + 1))] at hh
    nlinarith only [hh, hu.le]
  let F := ∫ y, f y ∂Q
  let r (y : Call34.BrightPath H) := f y/F
  obtain ⟨_, hr, hrN⟩ := normalize_near_one hp₁ (by simp) hf heN hsmall
  obtain ⟨hF, hL⟩ := native_homogeneous_observed_quotient G hα hκ hT hu.le R hiR R' hH
    (hf.integrable hp₁)
  obtain ⟨hfMeas, hfNonneg⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  have hLaw : Q' = Q.withDensity (ENNReal.ofReal ∘ r) := hL
  have hm : Measurable (ENNReal.ofReal ∘ r) := ENNReal.measurable_ofReal.comp (hfMeas.div_const _)
  have hAe : (fun y ↦ (Q'.rnDeriv Q y).toReal-1) =ᵐ[Q] (r-1) := by
    rw [hLaw]
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
      hm.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
        Measure.rnDeriv_self Q] with y hy hY
    rw [hy, hY, mul_one]
    change (ENNReal.ofReal (f y/F)).toReal-1 = f y/F-1
    rw [ENNReal.toReal_ofReal (div_nonneg (hfNonneg y) hF.le)]
  rw [eLpNorm_congr_ae hAe, ← ofReal_lpNorm (hr.sub hOne)]
  apply ENNReal.ofReal_le_ofReal
  change lpNorm (fun y ↦ r y-1) p Q ≤ 4 * a * u
  simpa only [mul_assoc] using hrN

/-- The normalized observed density for a paired graph lies within `O(u)` of one in `Lᵖ`. -/
theorem pair_path_rn_near_one (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (p : ℕ) (hp : p ≠ 0) :
    ∀ R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ R : GibbsQuarticPath P K 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u)
  rw [hK]
  intro R hiR
  exact harmonic_path_rn_near_one (pairSimpleGraph G) hα hκ hT hH R hiR p hp

/-- Total coupling chart for the original observed law family. Only the
strictly positive side carries target witnesses; zero and negative
values are given the harmless reference used off the right filter. -/
def positiveWindowLawFamily {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H))
    (X : ∀ u : ℝ, 0 < u → GibbsQuarticPath P K (fun _ ↦ u) 0 T)
    (u : ℝ) : Measure (Call34.BrightPath H) :=
  if hu : 0 < u then homogeneousObservedLaw (H := H) (X u hu) else Q

omit [IsProbabilityMeasure P] in
/-- At a positive coupling the family is precisely the original observed law. -/
theorem positiveWindowLawFamily_pos {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H))
    (X : ∀ u : ℝ, 0 < u → GibbsQuarticPath P K (fun _ ↦ u) 0 T) {u : ℝ} (hu : 0 < u) :
    positiveWindowLawFamily Q X u = homogeneousObservedLaw (H := H) (X u hu) := by
  unfold positiveWindowLawFamily
  exact dite_eq_left hu

end C173.RookPath
