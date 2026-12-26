/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Quasi-everywhere statements on diffuse measures

Let `S ⊆ ℝⁿ` be a Borel set. A measure `m` on the subtype `S` is *diffuse* when it charges no
measurable set whose image in `ℝⁿ` is polar. For such a measure every quasi-everywhere statement
on `S` holds `m`-almost everywhere (`ae_of_qe_of_diffuse`): the failure set lies in a Borel polar
set (`PLaplace.Capacity.exists_polar_borel_superset`), whose preimage in `S` is measurable with
polar image, hence `m`-null.

Applied to the total variation of a finite signed measure `s` on `S`, this gives:

* `integral_eq_of_qe`: Borel functions with a common finite bound q.e. that agree q.e. are
  integrable against `s.totalVariation` and have the same signed integral `∫ᵛ x, · ∂<•s`;
* `tendsto_integral_of_bounded_qe`: Borel functions bounded by a common constant q.e. and
  converging q.e. converge in signed integral, by dominated convergence.

The helper `EP1_isPolar_image_preimage` records that the image of the preimage in `S` of a polar
set is polar.
-/

public section

section EP1Helpers

namespace PLaplace.Capacity

/-- The image in `ℝⁿ` of the preimage in `S` of a polar set is polar. -/
theorem EP1_isPolar_image_preimage {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Set (Fin n → ℝ)) {N : Set (Fin n → ℝ)} (hN : IsPolar p N) :
    IsPolar p (Subtype.val '' (Subtype.val ⁻¹' N : Set S)) := by
  have hN0 : capacity p N = 0 := hN
  have hle : capacity p (Subtype.val '' (Subtype.val ⁻¹' N : Set S)) ≤ capacity p N :=
    wholeCap_mono hp (Set.image_preimage_subset _ _)
  exact le_antisymm (hle.trans hN0.le) bot_le

end PLaplace.Capacity

end EP1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

/-- On a Borel subset `S` of `ℝⁿ`, a measure `m` on `S` that charges no Borel set with polar
image turns a quasi-everywhere statement on `S` into an `m`-a.e. statement. -/
theorem ae_of_qe_of_diffuse {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) {m : Measure S}
    (hm : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) → m E = 0)
    {P₀ : S → Prop} (hq : IsPolar p (Subtype.val '' {x : S | ¬ P₀ x})) :
    ∀ᵐ x ∂m, P₀ x := by
  have _ : MeasurableSet S := hS
  obtain ⟨N, hFN, hNm, hNp⟩ := exists_polar_borel_superset hp hq
  have hE : MeasurableSet (Subtype.val ⁻¹' N : Set S) := measurable_subtype_coe hNm
  refine ae_iff.2 (measure_mono_null ?_ (hm _ hE (EP1_isPolar_image_preimage hp S hNp)))
  intro x hx
  exact hFN ⟨x, hx, rfl⟩

/-- Two Borel functions on a Borel `S` with a common finite bound quasi everywhere on `S` that
agree quasi everywhere on `S` are integrable against the total variation of a finite signed
measure with diffuse variation, and have the same signed integral. -/
theorem integral_eq_of_qe {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (s : SignedMeasure S)
    (hs : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) →
      s.totalVariation E = 0)
    {a b : S → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hB : ∃ M : ℝ≥0, IsPolar p (Subtype.val '' {x : S | ¬ (|a x| ≤ M ∧ |b x| ≤ M)}))
    (h : IsPolar p (Subtype.val '' {x : S | ¬ a x = b x})) :
    Integrable a s.totalVariation ∧ Integrable b s.totalVariation ∧
      ∫ᵛ x, a x ∂<•s = ∫ᵛ x, b x ∂<•s := by
  obtain ⟨M, hM⟩ := hB
  have hMae := ae_of_qe_of_diffuse hp S hS hs hM
  have hab := ae_of_qe_of_diffuse hp S hS hs h
  have hci : Integrable (fun _ : S => (M : ℝ)) s.totalVariation := integrable_const _
  refine ⟨hci.mono' ha.aestronglyMeasurable (hMae.mono fun x hx => ?_),
    hci.mono' hb.aestronglyMeasurable (hMae.mono fun x hx => ?_), ?_⟩
  · simpa [Real.norm_eq_abs] using hx.1
  · simpa [Real.norm_eq_abs] using hx.2
  · apply VectorMeasure.integral_congr_ae
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hab

/-- Borel functions on a Borel `S`, bounded by a common constant quasi everywhere on `S` and
converging quasi everywhere on `S`, converge in signed integral against a finite signed measure
with diffuse variation. -/
theorem tendsto_integral_of_bounded_qe {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (s : SignedMeasure S)
    (hs : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) →
      s.totalVariation E = 0)
    {a : ℕ → S → ℝ} {b : S → ℝ} (ha : ∀ j, Measurable (a j)) (hb : Measurable b)
    (hB : ∃ M : ℝ≥0,
      IsPolar p (Subtype.val '' {x : S | ¬ (|b x| ≤ M ∧ ∀ j, |a j x| ≤ M)}))
    (h : IsPolar p (Subtype.val '' {x : S | ¬ Tendsto (fun j => a j x) atTop (𝓝 (b x))})) :
    Tendsto (fun j => ∫ᵛ x, a j x ∂<•s) atTop (𝓝 (∫ᵛ x, b x ∂<•s)) := by
  have _ : Measurable b := hb
  obtain ⟨M, hM⟩ := hB
  have hMae := ae_of_qe_of_diffuse hp S hS hs hM
  have hlim := ae_of_qe_of_diffuse hp S hS hs h
  have hv : s.variation = s.totalVariation := (SignedMeasure.totalVariation_eq_variation s).symm
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ))
    (fun j => (ha j).aestronglyMeasurable) ?_ (fun j => ?_) ?_
  · rw [hv]
    exact integrable_const _
  · rw [hv]
    filter_upwards [hMae] with x hx
    simpa [Real.norm_eq_abs] using hx.2 j
  · rw [hv]
    exact hlim

end PLaplace.Capacity

end
