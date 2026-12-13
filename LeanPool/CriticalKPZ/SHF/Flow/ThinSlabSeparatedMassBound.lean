/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedTensorMoment
public import LeanPool.CriticalKPZ.SHF.Flow.SubseqDenseMoments
public import LeanPool.CriticalPolymerMoments.SHF.Flow.SlabProductsCore

import Mathlib.Probability.Independence.Integration

/-! # Uniform compact-mass bounds on separated slabs -/

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open Critical2DKPZ.SHF.Limit
open Critical2DKPZ.SHF.Tsai
open scoped CompactlySupported

namespace Critical2DKPZ.SHF.Flow

private theorem measurable_slabTensorMass (ϑ : ℝ) (N : ℕ) (s t : ℝ)
    (g g' : C_c(Plane, ℝ)) :
    Measurable (fun ω => ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) := by
  simpa only [compactTensorTest_apply] using
    measurable_polymerPairing ϑ N s t (compactTensorTest g g')

private theorem eventually_slabTensorMass_sq_bound (ϑ : ℝ)
    (hFlatSixthMomentInput : FlatSixthMomentBound ϑ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (g g' : C_c(Plane, ℝ))
    (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω => (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2) disorderLaw ∧
      ∫ ω, (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 ∂disorderLaw ≤ C := by
  obtain ⟨M, hM⟩ := eventually_compactTensor_product_rpow_bound ϑ hFlatSixthMomentInput
    1 (by norm_num) (by norm_num) hs hst (fun _ : Fin 1 => g) (fun _ => g')
  refine ⟨1 + max M 0, by positivity, ?_⟩
  filter_upwards [hM] with N hN
  let mass (ω : Disorder) : ℝ := ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω
  have h6 : Integrable (fun ω => |mass ω| ^ 6) disorderLaw ∧
      ∫ ω, |mass ω| ^ 6 ∂disorderLaw ≤ M := by
    have heq (ω : Disorder) :
        |∏ i : Fin 1, ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω| ^
          ((6 : ℝ) / ((1 : ℕ) : ℝ)) = |mass ω| ^ 6 := by
      norm_num [Fin.prod_univ_one, mass, Real.rpow_natCast]
    exact ⟨hN.1.congr (Eventually.of_forall heq),
      (integral_congr_ae (Eventually.of_forall fun ω => (heq ω).symm)).trans_le hN.2⟩
  have hpoint (ω : Disorder) : mass ω ^ 2 ≤ 1 + |mass ω| ^ 6 := by
    have hmass : 0 ≤ mass ω := integral_nonneg fun p => mul_nonneg (hg p.1) (hg' p.2)
    by_cases hle : mass ω ≤ 1
    · exact (pow_le_one₀ hmass hle).trans (le_add_of_nonneg_right (by positivity))
    · rw [abs_of_nonneg hmass]
      calc
        mass ω ^ 2 ≤ mass ω ^ 2 * mass ω ^ 4 :=
          le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_of_not_ge hle))
        _ = mass ω ^ 6 := by ring
        _ ≤ 1 + mass ω ^ 6 := le_add_of_nonneg_left zero_le_one
  have hmajor : Integrable (fun ω => 1 + |mass ω| ^ 6) disorderLaw :=
    (integrable_const (1 : ℝ)).add h6.1
  have hInt : Integrable (fun ω => mass ω ^ 2) disorderLaw :=
    hmajor.mono' ((measurable_slabTensorMass ϑ N s t g g').pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint ω)
  refine ⟨hInt, ?_⟩
  calc
    ∫ ω, mass ω ^ 2 ∂disorderLaw ≤ ∫ ω, 1 + |mass ω| ^ 6 ∂disorderLaw :=
      integral_mono hInt hmajor hpoint
    _ = 1 + ∫ ω, |mass ω| ^ 6 ∂disorderLaw := by
      rw [integral_add (integrable_const _) h6.1, integral_const]
      simp [Measure.real, measure_univ]
    _ ≤ 1 + max M 0 := add_le_add le_rfl (h6.2.trans (le_max_left _ _))

/-- For independent slab measures, one-slab moment bounds give a bound on the product. -/
theorem eventually_independentSlabTensorMass_sq_bound (ϑ : ℝ)
    (hFlatSixthMomentInput : FlatSixthMomentBound ϑ) {s t r u : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hr : 0 ≤ r) (hru : r < u)
    (hIndep : ∀ N, polymerRadonMeasure ϑ N s t ⟂ᵢ[disorderLaw] polymerRadonMeasure ϑ N r u)
    (g g' : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω =>
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N r u ω) ^ 2) disorderLaw ∧
      ∫ ω,
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N r u ω) ^ 2
        ∂disorderLaw ≤ C := by
  obtain ⟨CA, hCA, hA⟩ :=
    eventually_slabTensorMass_sq_bound ϑ hFlatSixthMomentInput hs hst g g' hg hg'
  obtain ⟨CB, hCB, hB⟩ :=
    eventually_slabTensorMass_sq_bound ϑ hFlatSixthMomentInput hr hru g g' hg hg'
  refine ⟨CA * CB, mul_pos hCA hCB, ?_⟩
  filter_upwards [hA, hB] with N hNA hNB
  have hχ : Measurable (fun μ : RandomMeasure.PlanePairRadonMeasure =>
      RandomMeasure.vaguePairing μ (compactTensorTest g g') ^ 2) :=
    (RandomMeasure.continuous_vaguePairing (compactTensorTest g g')).measurable.pow_const 2
  have hIndepSq :
      (fun ω => (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2) ⟂ᵢ[disorderLaw]
        (fun ω => (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N r u ω) ^ 2) := by
    simpa only [Function.comp_def, RandomMeasure.vaguePairing, polymerRadonMeasure,
      compactTensorTest_apply] using (hIndep N).comp hχ hχ
  refine ⟨hIndepSq.integrable_mul hNA.1 hNB.1, ?_⟩
  rw [hIndepSq.integral_fun_mul_eq_mul_integral hNA.1.aestronglyMeasurable
    hNB.1.aestronglyMeasurable]
  exact mul_le_mul hNA.2 hNB.2 (integral_nonneg fun ω => sq_nonneg _) hCA.le

/-- The product of squared compact tensor masses on two disjoint polymer slabs is eventually
integrable and uniformly bounded. The sixth-moment input supplies the required second moments,
and disorder-block independence factors their product. -/
theorem eventually_slabSeparatedTensorMass_sq_bound (ϑ : ℝ)
    (hFlatSixthMomentInput : FlatSixthMomentBound ϑ) {s t r u : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (htr : t < r) (hru : r < u)
    (g g' : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω =>
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N r u ω) ^ 2) disorderLaw ∧
      ∫ ω,
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N r u ω) ^ 2
        ∂disorderLaw ≤ C := by
  exact eventually_independentSlabTensorMass_sq_bound ϑ hFlatSixthMomentInput hs hst
    (hs.trans (hst.le.trans htr.le)) hru
    (fun N => indepFun_polymerRadonMeasure_of_le ϑ N hst htr.le hru) g g' hg hg'

end Critical2DKPZ.SHF.Flow

end
