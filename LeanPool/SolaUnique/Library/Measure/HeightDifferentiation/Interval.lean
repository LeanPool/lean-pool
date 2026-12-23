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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sets.Opens
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# Masses of height intervals

For an open height set `I: Opens ℝ`, a local signed datum `s` on `↥I` with height density `θ`,
and a compact interval `[a, b] ⊆ I` with `a < b`, `height_interval_mass` shows that `θ` is
integrable on the band `(a, b)`, that both Jordan parts give the band finite mass, and that the
signed mass of the band is `∫ θ` over it.

Helpers: `J2_band_eq_preimage` (the band is the preimage of `Set.Ioo a b`),
`J2_measurableSet_band`, `isCompact_preimage_Icc_of_subset_opens` (the preimage of `[a, b] ⊆ I` in
`↥I` is
compact), `J2_integrableOn_band`, and `J2_eventually_Icc_subset` (for `k ∈ I`, eventually
`[k, k + h] ⊆ I` as `h → 0⁺`; stated for).
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Radon

section J2Helpers

/-- The band `(a, b)` in `↥I` is the preimage of `Set.Ioo a b` under the inclusion. -/
theorem J2_band_eq_preimage (I : TopologicalSpace.Opens ℝ) (a b : ℝ) :
    band I a b = (Subtype.val : I → ℝ) ⁻¹' Set.Ioo a b :=
  rfl

/-- The band `(a, b)` is a measurable subset of `↥I`. -/
theorem J2_measurableSet_band (I : TopologicalSpace.Opens ℝ) (a b : ℝ) :
    MeasurableSet (band I a b) := by
  rw [J2_band_eq_preimage]
  exact measurable_subtype_coe measurableSet_Ioo

/-- A locally integrable function on `↥I` is integrable on the band `(a, b)` when
`[a, b] ⊆ I`. -/
theorem J2_integrableOn_band {I : TopologicalSpace.Opens ℝ} {θ : I → ℝ}
    (hθ : LocallyIntegrable θ (heightVol I)) {a b : ℝ} (hI : Set.Icc a b ⊆ (I : Set ℝ)) :
    IntegrableOn θ (band I a b) (heightVol I) := by
  refine (hθ.integrableOn_isCompact (isCompact_preimage_Icc_of_subset_opens hI)).mono_set ?_
  rintro t ⟨h1, h2⟩
  exact ⟨h1.le, h2.le⟩

/-- For `k ∈ I`, the interval `[k, k + h]` lies in `I` for all small `h > 0`. -/
theorem J2_eventually_Icc_subset (I : TopologicalSpace.Opens ℝ) {k : ℝ} (hk : k ∈ I) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Set.Icc k (k + h) ⊆ (I : Set ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp I.isOpen k hk
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh x hx
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2, hh.1, hh.2]

end J2Helpers

/-- On a compact interval `[a, b] ⊆ I` with `a < b`, the density is integrable on `(a, b)`, both
Jordan parts give `(a, b)` finite mass, and the signed mass of `(a, b)` is the integral of the
density there. -/
theorem height_interval_mass {I : TopologicalSpace.Opens ℝ} (s : LocalSigned I) {θ : I → ℝ}
    (hθ : HasHeightDensity I s θ) {a b : ℝ} (hab : a < b)
    (hI : Set.Icc a b ⊆ (I : Set ℝ)) :
    IntegrableOn θ (band I a b) (heightVol I) ∧
      s.pos (band I a b) < ⊤ ∧ s.neg (band I a b) < ⊤ ∧
      s.pos.real (band I a b) - s.neg.real (band I a b) =
        ∫ t in band I a b, θ t ∂heightVol I := by
  -- `a < b` is not needed: for `b ≤ a` the band is empty and every claim holds trivially.
  have _hab : a < b := hab
  obtain ⟨-, hloc, hpos, hneg⟩ := hθ
  have hint : IntegrableOn θ (band I a b) (heightVol I) := J2_integrableOn_band hloc hI
  have hmeas : MeasurableSet (band I a b) := J2_measurableSet_band I a b
  have hpos' : s.pos (band I a b) =
      ∫⁻ t in band I a b, ENNReal.ofReal (θ t) ∂heightVol I := by
    rw [hpos, withDensity_apply _ hmeas]
  have hneg' : s.neg (band I a b) =
      ∫⁻ t in band I a b, ENNReal.ofReal (-θ t) ∂heightVol I := by
    rw [hneg, withDensity_apply _ hmeas]
  refine ⟨hint, ?_, ?_, ?_⟩
  · rw [hpos']
    exact hint.lintegral_lt_top
  · rw [hneg']
    exact hint.neg.lintegral_lt_top
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, measureReal_def,
      measureReal_def, hpos', hneg']

end PLaplace.Radon

end
