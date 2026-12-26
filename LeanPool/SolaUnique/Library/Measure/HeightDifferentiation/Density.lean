/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sets.Opens

/-!
# Height densities of local signed data

For an open height set `I: Opens ℝ` and a local signed datum `s` on `↥I` whose variation
`s.pos + s.neg` is absolutely continuous with respect to `heightVol I`, `exists_heightDensity`
produces one Borel, locally integrable `θ: ↥I → ℝ` with `s.pos = θ⁺ dt` and `s.neg = θ⁻ dt`,
nonnegative everywhere when `s.neg = 0`. The density is built from the Radon–Nikodym derivatives
of the two Jordan parts, glued along the null set of their mutual singularity.

Helpers: `J1_sigmaFinite_heightVol` (`heightVol I` is σ-finite), `J1_enorm_le` (the pointwise bound
`‖r‖ₑ ≤ r⁺ + r⁻`), `J1_locallyIntegrable` (the two Jordan equalities force local integrability),
and `J1_hasHeightDensity_of` (they give `HasHeightDensity`).
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Radon

section J1Helpers

/-- Lebesgue measure on an open height set is σ-finite. -/
theorem J1_sigmaFinite_heightVol (I : TopologicalSpace.Opens ℝ) : SigmaFinite (heightVol I) := by
  refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
  have h := map_comap_subtype_coe I.isOpen.measurableSet (volume : Measure ℝ)
  have hres : SigmaFinite ((volume : Measure ℝ).restrict (I : Set ℝ)) := inferInstance
  rw [← h] at hres
  exact hres

/-- The extended norm of a real number is at most the sum of its positive and negative parts. -/
theorem J1_enorm_le (r : ℝ) : ‖r‖ₑ ≤ ENNReal.ofReal r + ENNReal.ofReal (-r) := by
  rcases le_total 0 r with h | h
  · rw [Real.eNorm_eq_ofReal h]
    exact le_self_add
  · rw [← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.2 h)]
    exact le_add_self

/-- A measurable `θ` whose positive and negative parts are densities of the two Jordan parts of a
local signed datum is locally integrable. -/
theorem J1_locallyIntegrable {I : TopologicalSpace.Opens ℝ} (s : LocalSigned I) {θ : I → ℝ}
    (hθ : Measurable θ)
    (hpos : s.pos = (heightVol I).withDensity (fun t => ENNReal.ofReal (θ t)))
    (hneg : s.neg = (heightVol I).withDensity (fun t => ENNReal.ofReal (-θ t))) :
    LocallyIntegrable θ (heightVol I) := by
  have := s.pos_lf
  have := s.neg_lf
  refine locallyIntegrable_iff.2 fun K hK => ⟨hθ.aestronglyMeasurable, ?_⟩
  have hKm : MeasurableSet K := hK.measurableSet
  have hposK : s.pos K < ⊤ := hK.measure_lt_top
  have hnegK : s.neg K < ⊤ := hK.measure_lt_top
  rw [hpos, withDensity_apply _ hKm] at hposK
  rw [hneg, withDensity_apply _ hKm] at hnegK
  change ∫⁻ t in K, ‖θ t‖ₑ ∂heightVol I < ⊤
  calc ∫⁻ t in K, ‖θ t‖ₑ ∂heightVol I
      ≤ ∫⁻ t in K, (ENNReal.ofReal (θ t) + ENNReal.ofReal (-θ t)) ∂heightVol I :=
        lintegral_mono fun t => J1_enorm_le (θ t)
    _ = ∫⁻ t in K, ENNReal.ofReal (θ t) ∂heightVol I +
          ∫⁻ t in K, ENNReal.ofReal (-θ t) ∂heightVol I :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp hθ) _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hposK, hnegK⟩

/-- The two Jordan equalities for a measurable `θ` give `HasHeightDensity`. -/
theorem J1_hasHeightDensity_of {I : TopologicalSpace.Opens ℝ} (s : LocalSigned I) {θ : I → ℝ}
    (hθ : Measurable θ)
    (hpos : s.pos = (heightVol I).withDensity (fun t => ENNReal.ofReal (θ t)))
    (hneg : s.neg = (heightVol I).withDensity (fun t => ENNReal.ofReal (-θ t))) :
    HasHeightDensity I s θ :=
  ⟨hθ, J1_locallyIntegrable s hθ hpos hneg, hpos, hneg⟩

end J1Helpers

/-- A local signed datum on an open height set whose variation is absolutely continuous with
respect to Lebesgue measure has a Borel, locally integrable real density recovering both Jordan
parts; for a positive datum the density can be chosen nonnegative everywhere. -/
theorem exists_heightDensity {I : TopologicalSpace.Opens ℝ} (s : LocalSigned I)
    (hac : s.pos + s.neg ≪ heightVol I) :
    ∃ θ : I → ℝ, HasHeightDensity I s θ ∧ (s.neg = 0 → ∀ t, 0 ≤ θ t) := by
  classical
  have := s.pos_lf
  have := s.neg_lf
  have := J1_sigmaFinite_heightVol I
  have hpos_ac : s.pos ≪ heightVol I := fun A hA => by
    have h := hac hA
    simp only [FunLike.coe_add, Pi.add_apply, add_eq_zero] at h
    exact h.1
  have hneg_ac : s.neg ≪ heightVol I := fun A hA => by
    have h := hac hA
    simp only [FunLike.coe_add, Pi.add_apply, add_eq_zero] at h
    exact h.2
  obtain ⟨f, hfdef⟩ : ∃ f, f = s.pos.rnDeriv (heightVol I) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = s.neg.rnDeriv (heightVol I) := ⟨_, rfl⟩
  have hf_eq : (heightVol I).withDensity f = s.pos := by
    rw [hfdef]
    exact Measure.withDensity_rnDeriv_eq _ _ hpos_ac
  have hg_eq : (heightVol I).withDensity g = s.neg := by
    rw [hgdef]
    exact Measure.withDensity_rnDeriv_eq _ _ hneg_ac
  have hf_fin : ∀ᵐ t ∂heightVol I, f t < ⊤ := by
    rw [hfdef]
    exact Measure.rnDeriv_lt_top _ _
  have hg_fin : ∀ᵐ t ∂heightVol I, g t < ⊤ := by
    rw [hgdef]
    exact Measure.rnDeriv_lt_top _ _
  have hf_meas : Measurable f := by
    rw [hfdef]
    exact Measure.measurable_rnDeriv _ _
  have hg_meas : Measurable g := by
    rw [hgdef]
    exact Measure.measurable_rnDeriv _ _
  have hneg_zero : ∀ r : ENNReal, ENNReal.ofReal (-r.toReal) = 0 := fun r =>
    ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 ENNReal.toReal_nonneg)
  by_cases h0 : s.neg = 0
  · -- Positive case: the real version of the positive derivative alone.
    have hθm : Measurable fun t => (f t).toReal := hf_meas.ennreal_toReal
    have hpos : s.pos = (heightVol I).withDensity (fun t => ENNReal.ofReal ((f t).toReal)) := by
      refine hf_eq.symm.trans (withDensity_congr_ae ?_)
      filter_upwards [hf_fin] with t ht
      exact (ENNReal.ofReal_toReal ht.ne).symm
    have hneg : s.neg = (heightVol I).withDensity (fun t => ENNReal.ofReal (-(f t).toReal)) := by
      have hz : (fun t => ENNReal.ofReal (-(f t).toReal)) = 0 := funext fun t => hneg_zero (f t)
      rw [h0, hz, withDensity_zero]
    exact ⟨fun t => (f t).toReal, J1_hasHeightDensity_of s hθm hpos hneg,
      fun _ _ => ENNReal.toReal_nonneg⟩
  · -- General case: glue the two derivatives along the singularity set.
    obtain ⟨T, hTdef⟩ : ∃ T, T = s.singular.nullSet := ⟨_, rfl⟩
    have hTm : MeasurableSet T := hTdef ▸ s.singular.measurableSet_nullSet
    have hpos_T : s.pos.restrict Tᶜ = s.pos := hTdef ▸ s.singular.restrict_compl_nullSet'
    have hneg_T : s.neg.restrict T = s.neg := hTdef ▸ s.singular.restrict_nullSet'
    obtain ⟨θ, hθdef⟩ : ∃ θ : I → ℝ,
        θ = T.piecewise (fun t => -(g t).toReal) (fun t => (f t).toReal) := ⟨_, rfl⟩
    have hθm : Measurable θ := by
      rw [hθdef]
      exact Measurable.piecewise hTm hg_meas.ennreal_toReal.neg hf_meas.ennreal_toReal
    have hpos : s.pos = (heightVol I).withDensity (fun t => ENNReal.ofReal (θ t)) := by
      calc s.pos = ((heightVol I).withDensity f).restrict Tᶜ := by rw [hf_eq, hpos_T]
        _ = (heightVol I).withDensity (Tᶜ.indicator f) := by
          rw [restrict_withDensity hTm.compl, withDensity_indicator hTm.compl]
        _ = _ := withDensity_congr_ae ?_
      filter_upwards [hf_fin] with t ht
      by_cases htT : t ∈ T
      · rw [Set.indicator_of_notMem (s := Tᶜ) (fun h => h htT), hθdef,
          Set.piecewise_eq_of_mem _ _ _ htT, hneg_zero]
      · rw [Set.indicator_of_mem (s := Tᶜ) htT, hθdef, Set.piecewise_eq_of_notMem _ _ _ htT,
          ENNReal.ofReal_toReal ht.ne]
    have hneg : s.neg = (heightVol I).withDensity (fun t => ENNReal.ofReal (-θ t)) := by
      calc s.neg = ((heightVol I).withDensity g).restrict T := by rw [hg_eq, hneg_T]
        _ = (heightVol I).withDensity (T.indicator g) := by
          rw [restrict_withDensity hTm, withDensity_indicator hTm]
        _ = _ := withDensity_congr_ae ?_
      filter_upwards [hg_fin] with t ht
      by_cases htT : t ∈ T
      · rw [Set.indicator_of_mem htT, hθdef, Set.piecewise_eq_of_mem _ _ _ htT, neg_neg,
          ENNReal.ofReal_toReal ht.ne]
      · rw [Set.indicator_of_notMem htT, hθdef, Set.piecewise_eq_of_notMem _ _ _ htT,
          hneg_zero]
    exact ⟨θ, J1_hasHeightDensity_of s hθm hpos hneg, fun h => absurd h h0⟩

end PLaplace.Radon

end
