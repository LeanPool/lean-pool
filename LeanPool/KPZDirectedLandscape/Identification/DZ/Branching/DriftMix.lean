/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
public import Mathlib.MeasureTheory.Measure.Prod

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry

/-!
# Mixtures of drifted Brownian laws

`branchMix ρ` is the mixture `∫ brownianLaw 2 σ ρ(dσ)` as a measure on paths: the dominating law
in the mixture form of the Airy₂ density input (Dauvergne 2024, ruling R-U7). Integrals against it
(`branchMix_apply`, `branchMix_prod_apply`) reduce to a uniform bound for drifts `|σ| ≤ D` plus the
mass `ρ{|σ| > D}` (`branchMix_le`, `branchMix_prod_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

private theorem measurable_driftPair :
    Measurable fun p : ℝ × C(ℝ, ℝ) => addDrift p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).comp measurable_snd).add (measurable_fst.mul_const x)

/-- The mixture `∫ brownianLaw 2 σ ρ(dσ)`. -/
@[expose] noncomputable def branchMix (ρ : Measure ℝ) : Measure C(ℝ, ℝ) :=
  (ρ.prod (brownianLaw 2 0 : Measure C(ℝ, ℝ))).map fun p => addDrift p.1 p.2

instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (branchMix ρ) :=
  ⟨by rw [branchMix, Measure.map_apply measurable_driftPair MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- A drifted Brownian law is the driftless one plus a linear function. -/
theorem brownianLaw_map_addDrift (a σ : ℝ) :
    (brownianLaw 2 a : Measure C(ℝ, ℝ)).map (addDrift σ) = brownianLaw 2 (a + σ) := by
  rw [← ProbabilityMeasure.toMeasure_map, eq_brownianLaw_of_is_two_sided_brownian
    (is_two_sided_brownian_map_addDrift (is_two_sided_brownian_brownianLaw 2 a) σ)]

theorem measurable_brownianLaw_apply {S : Set C(ℝ, ℝ)} (hS : MeasurableSet S) :
    Measurable fun σ : ℝ => (brownianLaw 2 σ : Measure C(ℝ, ℝ)) S := by
  have h := measurable_measure_prodMk_left (ν := (brownianLaw 2 0 : Measure C(ℝ, ℝ)))
    (measurable_driftPair hS)
  convert h using 2 with σ
  rw [← zero_add σ, ← brownianLaw_map_addDrift, Measure.map_apply (measurable_addDrift _) hS,
    zero_add]
  rfl

/-- Integrals over the mixture times an independent factor. -/
theorem branchMix_prod_apply {β : Type*} [MeasurableSpace β] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (lam : Measure β) [IsProbabilityMeasure lam]
    {S : Set (C(ℝ, ℝ) × β)} (hS : MeasurableSet S) :
    ((branchMix ρ).prod lam) S =
      ∫⁻ σ, ((brownianLaw 2 σ : Measure C(ℝ, ℝ)).prod lam) S ∂ρ := by
  have hf := measurable_driftPair
  have hg : Measurable fun q : ℝ × (C(ℝ, ℝ) × β) => (addDrift q.1 q.2.1, q.2.2) :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : (branchMix ρ).prod lam =
      (ρ.prod ((brownianLaw 2 0 : Measure C(ℝ, ℝ)).prod lam)).map
        fun q => (addDrift q.1 q.2.1, q.2.2) := by
    have h := Measure.map_prod_map (ρ.prod (brownianLaw 2 0 : Measure C(ℝ, ℝ))) lam hf measurable_id
    rw [Measure.map_id] at h
    rw [branchMix, h, ← (measurePreserving_prodAssoc ρ
      (brownianLaw 2 0 : Measure C(ℝ, ℝ)) lam).map_eq,
      Measure.map_map hg MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [h1, Measure.map_apply hg hS, Measure.prod_apply (hg hS)]
  refine lintegral_congr fun σ => ?_
  have h2 := Measure.map_prod_map (brownianLaw 2 0 : Measure C(ℝ, ℝ)) lam (measurable_addDrift σ)
    measurable_id
  rw [Measure.map_id, brownianLaw_map_addDrift, zero_add] at h2
  rw [h2, Measure.map_apply ((measurable_addDrift σ).prodMap measurable_id) hS]
  rfl

theorem branchMix_apply (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {S : Set C(ℝ, ℝ)}
    (hS : MeasurableSet S) :
    branchMix ρ S = ∫⁻ σ, (brownianLaw 2 σ : Measure C(ℝ, ℝ)) S ∂ρ := by
  have h := branchMix_prod_apply ρ (Measure.dirac ()) (measurable_fst (β := Unit) hS)
  have e : (Prod.fst ⁻¹' S : Set (C(ℝ, ℝ) × Unit)) = S ×ˢ univ := by ext; simp
  rw [e] at h
  simpa [Measure.prod_prod] using h

private theorem lintegral_split (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (D : ℝ) {g : ℝ → ℝ≥0∞}
    {B : ℝ≥0∞} (h1 : ∀ σ, g σ ≤ 1) (hB : ∀ σ, |σ| ≤ D → g σ ≤ B) :
    ∫⁻ σ, g σ ∂ρ ≤ B + ρ {σ | D < |σ|} := by
  set T := {σ : ℝ | D < |σ|}
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  calc ∫⁻ σ, g σ ∂ρ ≤ ∫⁻ σ, (B + T.indicator 1 σ) ∂ρ := by
        refine lintegral_mono fun σ => ?_
        by_cases hσ : σ ∈ T
        · rw [indicator_of_mem hσ]; exact (h1 σ).trans le_add_self
        · exact (hB σ (not_lt.1 hσ)).trans le_self_add
    _ = B + ρ T := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hT]

/-- A bound uniform over drifts `|σ| ≤ D` passes to the mixture, up to `ρ{|σ| > D}`. -/
theorem branchMix_prod_le {β : Type*} [MeasurableSpace β] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (lam : Measure β) [IsProbabilityMeasure lam]
    {S : Set (C(ℝ, ℝ) × β)} (hS : MeasurableSet S) {D : ℝ} {B : ℝ≥0∞}
    (hB : ∀ σ, |σ| ≤ D → ((brownianLaw 2 σ : Measure C(ℝ, ℝ)).prod lam) S ≤ B) :
    ((branchMix ρ).prod lam) S ≤ B + ρ {σ | D < |σ|} := by
  rw [branchMix_prod_apply ρ lam hS]
  exact lintegral_split ρ D (fun _ => prob_le_one) hB

theorem branchMix_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {S : Set C(ℝ, ℝ)}
    (hS : MeasurableSet S) {D : ℝ} {B : ℝ≥0∞}
    (hB : ∀ σ, |σ| ≤ D → (brownianLaw 2 σ : Measure C(ℝ, ℝ)) S ≤ B) :
    branchMix ρ S ≤ B + ρ {σ | D < |σ|} := by
  rw [branchMix_apply ρ hS]
  exact lintegral_split ρ D (fun _ => prob_le_one) hB

end KPZIdentification.DZ.Branching

end
