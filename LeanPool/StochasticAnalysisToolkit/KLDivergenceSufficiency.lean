/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Projection

/-!
# Equality in the data processing inequality: sufficiency

For finite measures `μ, ν` and a measurable map `Y`, the data processing inequality
`InformationTheory.klDiv_map_le` gives `KL(Y₊μ ‖ Y₊ν) ≤ KL(μ ‖ ν)`. When `KL(μ ‖ ν) < ∞`,
equality holds if and only if `Y` is **sufficient** for `{μ, ν}`: `μ` has a density against `ν`
that is a function of `Y` (Kullback–Leibler 1951). A map with a measurable left inverse
(`InformationTheory.klDiv_map_eq_of_ae_leftInverse`) keeps all the information and is the
extreme case; sufficiency is much weaker. For instance the doubling map `x ↦ 2x mod 1` of
`[0, 1)` is sufficient for the Lebesgue measure and any law whose density has period `1/2`.

The proof is Csiszár's Pythagorean identity for the projection onto the measures under which `Y`
has law `Y₊μ` (Tau Ceti's `TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`):
`KL(μ ‖ ν) = KL(Y₊μ ‖ Y₊ν) + KL(μ ‖ ν.fitLaw Y (Y₊μ))`, and the projection has the density
`d(Y₊μ)/d(Y₊ν) ∘ Y` against `ν`.

## Main results

* `InformationTheory.klDiv_map_eq_of_eq_withDensity_comp`: a density that factors through `Y`
  gives equality.
* `InformationTheory.klDiv_map_eq_iff`: for `KL(μ ‖ ν) < ∞`, equality holds iff
  `μ = ν.withDensity (g ∘ Y)` for a measurable `g`.
* `InformationTheory.klDiv_map_eq_iff_rnDeriv`: the same with `dμ/dν =ᵐ[ν] g ∘ Y`.
* `InformationTheory.exists_rnDeriv_eq_comp_of_ae_leftInverse`: a map with a measurable left
  inverse almost everywhere is sufficient.

## References

* S. Kullback and R. A. Leibler, *On information and sufficiency*, Ann. Math. Statist. 22 (1951),
  79–86, doi:10.1214/aoms/1177729694.
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probability 3 (1975), 146–158, doi:10.1214/aop/1176996454.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Y : 𝓧 → 𝓨}

/-- **Sufficiency implies equality** in the data processing inequality: if `μ` has a density
against `ν` that factors through `Y`, then `KL(Y₊μ ‖ Y₊ν) = KL(μ ‖ ν)`. -/
theorem klDiv_map_eq_of_eq_withDensity_comp (hY : Measurable Y) {g : 𝓨 → ℝ≥0∞}
    (hg : Measurable g) (hμ : μ = ν.withDensity (g ∘ Y)) :
    klDiv (μ.map Y) (ν.map Y) = klDiv μ ν := by
  have hmap : μ.map Y = (ν.map Y).withDensity g := by
    rw [hμ]
    exact Measure.map_withDensity_comp hY.aemeasurable hg.aemeasurable
  have hfit : ν.fitLaw Y (μ.map Y) = μ := by
    rw [hmap, Measure.fitLaw_withDensity hY hg.aemeasurable, hμ]
    rfl
  rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw hY rfl, hfit, klDiv_self, add_zero]

/-- **Equality in the data processing inequality**: for `KL(μ ‖ ν) < ∞`,
`KL(Y₊μ ‖ Y₊ν) = KL(μ ‖ ν)` if and only if `μ = ν.withDensity (g ∘ Y)` for a measurable `g`,
that is, `Y` is sufficient for `{μ, ν}`. The density can be taken to be `d(Y₊μ)/d(Y₊ν)`. -/
theorem klDiv_map_eq_iff (hY : Measurable Y) (hKL : klDiv μ ν ≠ ∞) :
    klDiv (μ.map Y) (ν.map Y) = klDiv μ ν ↔
      ∃ g : 𝓨 → ℝ≥0∞, Measurable g ∧ μ = ν.withDensity (g ∘ Y) := by
  refine ⟨fun h => ?_, fun ⟨g, hg, hμ⟩ => klDiv_map_eq_of_eq_withDensity_comp hY hg hμ⟩
  have hP := TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw (σ := μ) (π := ν) hY rfl
  have hmapne : klDiv (μ.map Y) (ν.map Y) ≠ ∞ := h ▸ hKL
  have hzero : klDiv μ (ν.fitLaw Y (μ.map Y)) = 0 := by
    have h2 : klDiv (μ.map Y) (ν.map Y) + klDiv μ (ν.fitLaw Y (μ.map Y)) =
        klDiv (μ.map Y) (ν.map Y) + 0 := by rw [← hP, h, add_zero]
    exact (ENNReal.add_right_inj hmapne).1 h2
  have := Measure.isFiniteMeasure_fitLaw (π := ν) (μ := μ.map Y) hY
  refine ⟨(μ.map Y).rnDeriv (ν.map Y), Measure.measurable_rnDeriv _ _, ?_⟩
  exact (klDiv_eq_zero_iff.1 hzero).trans (Measure.fitLaw_def _ _ _)

/-- **Equality in the data processing inequality**, density form: for `KL(μ ‖ ν) < ∞`, equality
holds if and only if `dμ/dν` has a version that is a measurable function of `Y`. -/
theorem klDiv_map_eq_iff_rnDeriv (hY : Measurable Y) (hKL : klDiv μ ν ≠ ∞) :
    klDiv (μ.map Y) (ν.map Y) = klDiv μ ν ↔
      ∃ g : 𝓨 → ℝ≥0∞, Measurable g ∧ μ.rnDeriv ν =ᵐ[ν] g ∘ Y := by
  have hac : μ ≪ ν := (klDiv_ne_top_iff.1 hKL).1
  rw [klDiv_map_eq_iff hY hKL]
  refine ⟨fun ⟨g, hg, hμ⟩ => ⟨g, hg, ?_⟩, fun ⟨g, hg, hd⟩ => ⟨g, hg, ?_⟩⟩
  · rw [hμ]
    exact Measure.rnDeriv_withDensity _ (hg.comp hY)
  · rw [← withDensity_congr_ae hd, Measure.withDensity_rnDeriv_eq _ _ hac]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- A map with a measurable left inverse almost everywhere is sufficient: `dμ/dν` is a function
of `Y`. -/
theorem exists_rnDeriv_eq_comp_of_ae_leftInverse {Z : 𝓨 → 𝓧} (hZ : Measurable Z)
    (hν : ∀ᵐ x ∂ν, Z (Y x) = x) :
    ∃ g : 𝓨 → ℝ≥0∞, Measurable g ∧ μ.rnDeriv ν =ᵐ[ν] g ∘ Y :=
  ⟨μ.rnDeriv ν ∘ Z, (Measure.measurable_rnDeriv _ _).comp hZ, by
    filter_upwards [hν] with x hx
    simp [hx]⟩

end InformationTheory
