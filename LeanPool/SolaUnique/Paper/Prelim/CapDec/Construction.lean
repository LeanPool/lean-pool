/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Cap Dec: Construction -/

public section

open MeasureTheory Set

namespace PLaplace.Paper.cap_dec

private theorem totalVariation_restrict {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    {E : Set X} (hE : MeasurableSet E) :
    SignedMeasure.totalVariation (μ.restrict E) = μ.totalVariation.restrict E := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_restrict hE]

private theorem restrict_eq_concentrated {X : Type*} [MeasurableSpace X]
    {μ μd : SignedMeasure X} {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEF : E ⊆ F) (hμ : μ = μd + μ.restrict E) (hd : μd.totalVariation F = 0) :
    μ.restrict F = μ.restrict E := by
  have hd0 : μd.restrict F = 0 := by
    refine VectorMeasure.ext fun S hS => ?_
    rw [VectorMeasure.restrict_apply _ hF hS, zero_apply]
    exact μd.null_of_totalVariation_zero (measure_mono_null inter_subset_right hd)
  calc
    μ.restrict F = (μd + μ.restrict E).restrict F := congrArg (·.restrict F) hμ
    _ = μ.restrict E := by
      rw [VectorMeasure.restrict_add, hd0, zero_add, μ.restrict_restrict hF hE,
        inter_eq_right.mpr hEF]

/-- `cap-dec#construction`.
Restricting to a polar Borel set of maximal variation and to its complement gives the unique
concentrated and diffuse signed parts. The Jordan parts of the concentrated restriction give
the positive and negative measures of the decomposition in (decdec). -/
theorem construction {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (_hpn : p < n) (μ : SignedMeasure ↥(P.carrier Ω)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ E₀ : Set ↥(P.carrier Ω), MeasurableSet E₀ ∧ IsPolar p (Subtype.val '' E₀) ∧
      let μd : SignedMeasure ↥(P.carrier Ω) := μ.restrict E₀ᶜ
      let μc : SignedMeasure ↥(P.carrier Ω) := μ.restrict E₀
      μ = μd + μc ∧
      IsCapacitaryDecomposition p P Ω hΩb μ μd
        ⟨μc.toJordanDecomposition.posPart, inferInstance⟩
        ⟨μc.toJordanDecomposition.negPart, inferInstance⟩ ∧
      ∀ νd νc : SignedMeasure ↥(P.carrier Ω),
        μ = νd + νc →
        (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
          νd.totalVariation E = 0) →
        (∃ E : Set ↥(P.carrier Ω), MeasurableSet E ∧ IsPolar p (Subtype.val '' E) ∧
          νc = μ.restrict E) →
        νd = μd ∧ νc = μc := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp₁ : 1 < p := by linarith
  let Pol : Set ↥(P.carrier Ω) → Prop := fun E => IsPolar p (Subtype.val '' E)
  have hUnion (A : ℕ → Set ↥(P.carrier Ω)) (hA : ∀ j, Pol (A j)) : Pol (⋃ j, A j) := by
    change IsPolar p (Subtype.val '' (⋃ j, A j))
    rw [image_iUnion]
    exact isPolar_iUnion hp₁ hA
  have hUnion₂ (E F : Set ↥(P.carrier Ω)) (hE : Pol E) (hF : Pol F) : Pol (E ∪ F) := by
    change IsPolar p (Subtype.val '' (E ∪ F))
    rw [image_union]
    exact isPolar_union hp₁ hE hF
  have hSubset (E F : Set ↥(P.carrier Ω)) (hEF : E ⊆ F) (hF : Pol F) : Pol E :=
    isPolar_mono (image_mono hEF) hF
  have hEmpty : Pol ∅ := by
    change IsPolar p (Subtype.val '' (∅ : Set ↥(P.carrier Ω)))
    rw [image_empty]
    exact isPolar_empty hp₁
  -- The countable union of nearly maximizing sets captures all polar mass.
  obtain ⟨E₀, hE₀, hE₀pol, hmax⟩ :=
    DMOP.DD1_exists_maximal Pol hUnion hUnion₂ hSubset hEmpty μ.totalVariation
  let μd : SignedMeasure ↥(P.carrier Ω) := μ.restrict E₀ᶜ
  let μc : SignedMeasure ↥(P.carrier Ω) := μ.restrict E₀
  have hsplit : μ = μd + μc := by
    rw [add_comm]
    exact (VectorMeasure.restrict_add_restrict_compl hE₀).symm
  have hdiff (E : Set ↥(P.carrier Ω)) (hE : MeasurableSet E) (hEpol : Pol E) :
      μd.totalVariation E = 0 := by
    change SignedMeasure.totalVariation (μ.restrict E₀ᶜ) E = 0
    rw [totalVariation_restrict μ hE₀.compl, Measure.restrict_apply hE, ← sdiff_eq]
    exact hmax E hE hEpol
  have hconcentrated : μc.totalVariation E₀ᶜ = 0 := by
    change SignedMeasure.totalVariation (μ.restrict E₀) E₀ᶜ = 0
    rw [totalVariation_restrict μ hE₀, Measure.restrict_apply hE₀.compl, compl_inter_self,
      measure_empty]
  have hJordan : μc.toJordanDecomposition.posPart.toSignedMeasure -
      μc.toJordanDecomposition.negPart.toSignedMeasure = μc :=
    μc.toSignedMeasure_toJordanDecomposition
  have hparts :
      μc.toJordanDecomposition.posPart E₀ᶜ = 0 ∧ μc.toJordanDecomposition.negPart E₀ᶜ = 0 := by
    simpa only [SignedMeasure.totalVariation, add_apply, add_eq_zero] using hconcentrated
  refine ⟨E₀, hE₀, hE₀pol, hsplit, ?_, ?_⟩
  · refine ⟨?_, hdiff, μc.toJordanDecomposition.mutuallySingular,
      ⟨E₀, hE₀, hE₀pol, hparts.1⟩, ⟨E₀, hE₀, hE₀pol, hparts.2⟩⟩
    change μ = μd + μc.toJordanDecomposition.posPart.toSignedMeasure -
      μc.toJordanDecomposition.negPart.toSignedMeasure
    rw [add_sub_assoc, hJordan]
    exact hsplit
  · rintro νd νc hν hνdiff ⟨E, hE, hEpol, hc⟩
    -- On the union of the two carriers, the restrictions equal the concentrated parts.
    let F := E ∪ E₀
    have hF : MeasurableSet F := hE.union hE₀
    have hFpol : Pol F := hUnion₂ E E₀ hEpol hE₀pol
    have hFc : μ.restrict F = μc :=
      restrict_eq_concentrated hE₀ hF subset_union_right hsplit (hdiff F hF hFpol)
    have hFν : μ.restrict F = νc := by
      rw [hc]
      exact restrict_eq_concentrated hE hF subset_union_left (by rw [← hc]; exact hν)
        (hνdiff F hF hFpol)
    have hEq : νc = μc := hFν.symm.trans hFc
    refine ⟨add_right_cancel (b := μc) ?_, hEq⟩
    calc
      νd + μc = μ := by rw [← hEq, ← hν]
      _ = μd + μc := hsplit

end PLaplace.Paper.cap_dec

end
