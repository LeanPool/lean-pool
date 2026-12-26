/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Slice measures (`eq:slice-measure`)

Subsection "Slice
measures": "With `t ∈ ℝ` and `φ₀ ∈ C_c^∞(Ω)` we define the slice measure
`γ_{t,φ₀} := φ₀ ℋ^{n-1} ⌞ (Ω ∩ {x₁ = t})`, which is a finite signed measure with compact support
in `Ω`."

* `x₁` is the coordinate `0: Fin n` (so `n ≠ 0`, `[NeZero n]`; the standing assumption gives
  `n > 2`).
* `ℋ^{n-1}` is Mathlib's `(n-1)`-dimensional Hausdorff measure `μH[n - 1]` of the coordinate space
  `Fin n → ℝ`. Its metric is the supremum metric, but on a coordinate hyperplane `{x₁ = t}` this
  measure is the Lebesgue measure of `ℝ^{n-1}` (the hyperplane is isometric to `Fin (n-1) → ℝ`,
  and Mathlib's `hausdorffMeasure_pi_real`), which is also the normalized Euclidean `ℋ^{n-1}` of
  the source on that hyperplane. The measure is used only on such hyperplanes. (Mathlib's
  Euclidean Hausdorff measure is unnormalized and would differ by a constant factor.)
* The signed measure `φ₀ ν` is `ν.withDensityᵥ φ₀` (Mathlib). `φ₀` is integrable for the
  restricted Hausdorff measure because it is continuous with compact support and the slice of a
  compact set has finite `ℋ^{n-1}` measure, so the integrability fallback of `withDensityᵥ` is
  never reached on the carrier fixed by the three hypotheses on `φ₀`, which do not enter the body.
* Measures on `Ω` are extended by zero to `Ω̄` (graph conventions), so the slice measure is a
  finite signed measure on the frozen carrier `↥(P.carrier Ω)` of either problem: the Hausdorff
  measure restricted to `Ω ∩ {x₁ = t}`, pulled back to the subtype (which contains `Ω`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `eq:slice-measure`: the slice measure `γ_{t,φ₀} = φ₀ ℋ^{n-1} ⌞ (Ω ∩ {x₁ = t})`
for `φ₀ ∈ C_c^∞(Ω)`, as a finite signed measure on the carrier `𝓜` of the problem `P`. -/
noncomputable def sliceMeasure {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (t : ℝ) (φ₀ : (Fin n → ℝ) → ℝ)
    (_hφ : ContDiff ℝ ∞ φ₀) (_hφc : HasCompactSupport φ₀)
    (_hφΩ : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))) : SignedMeasure ↥(P.carrier Ω) :=
  (((Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin n → ℝ)).restrict
      ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t})).comap Subtype.val).withDensityᵥ
    (fun x => φ₀ (x : Fin n → ℝ))


/-- A linear combination of slice measures has all its mass on the open domain. -/
theorem slice_span_mass {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (T : Set ℝ)
    {γ : SignedMeasure ↥(P.carrier Ω)}
    (hγ : γ ∈ Submodule.span ℝ {σ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure P Ω t φ hφ hc hΩφ}) :
    γ Set.univ = γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} := by
  let A : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
  have hA : MeasurableSet A := measurable_subtype_coe Ω.isOpen.measurableSet
  have hz : γ Aᶜ = 0 := by
    induction hγ using Submodule.span_induction with
    | mem σ hσ =>
      obtain ⟨t, _, φ, hφ, hc, hΩφ, rfl⟩ := hσ
      let μ := ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap
          (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
      apply (μ.withDensityᵥ_absolutelyContinuous (fun x : ↥(P.carrier Ω) => φ x))
        (s := Aᶜ)
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA.compl]
      have hC := P.measurableSet_carrier Ω
      let e := MeasurableEmbedding.subtype_coe hC
      change ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap Subtype.val Aᶜ = 0
      rw [e.comap_apply, Measure.restrict_apply
        (e.measurableSet_image.mpr hA.compl)]
      have hempty : Subtype.val '' Aᶜ ∩ ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro _ ⟨⟨x, hx, rfl⟩, hxΩ, _⟩
        exact hx hxΩ
      rw [hempty, measure_empty]
    | zero => exact zero_apply _
    | add a b _ _ ha hb => rw [add_apply, ha, hb, add_zero]
    | smul a σ _ hσ => rw [smul_apply, hσ, smul_zero]
  change γ Set.univ = γ A
  have h := congrArg (fun σ : SignedMeasure ↥(P.carrier Ω) => σ Set.univ)
    (VectorMeasure.restrict_add_restrict_compl (v := γ) hA)
  simpa only [add_apply, VectorMeasure.restrict_apply_univ, hz, add_zero] using h.symm
end PLaplace.Paper

end
