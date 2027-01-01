/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Almost-everywhere Jacobians of bi-Lipschitz charts

For a chart `Ψ` with `LipPair Ψ L₁ L₂`, `jacobian_inverse_ae` proves: `Ψ` and `Ψ.symm` send
null subsets of their sources to null sets; the entries of the coordinate Jacobian of `Ψ` are
measurable and those of `y ↦ J Ψ.symm (Ψ y)` are a.e. measurable on the source; a.e. on the
source both maps are differentiable, the two Jacobians are mutually inverse, and they are bounded
by `L₁`, `L₂` in Euclidean operator norm.

The Euclidean length `len` is transported to the norm of `EuclideanSpace ℝ (Fin n)`
`PLaplace.len_eq_euclideanNorm`; a Euclidean-Lipschitz map is Lipschitz for the sup norm
`X1_exists_lipschitzOnWith`, so it maps null sets to null sets through the Hausdorff measure
`X1_volume_image_eq_zero` and is differentiable a.e. by Rademacher. The inverse identities
come from the chain rule for `Ψ.symm ∘ Ψ = id` and `Ψ ∘ Ψ.symm = id`, and the bounds from the
Lipschitz bound of the derivative of the conjugated map (`X1_len_apply_le`).
`X1_exists_measurable_good_set` turns the a.e. clause into a measurable good set.
-/

public section

open MeasureTheory
open scoped NNReal Matrix

namespace PLaplace

section X1Helpers

open Filter Topology

/-- A map that is `L`-Lipschitz on `s` for the Euclidean length is, conjugated by the
identification with `EuclideanSpace`, `L`-Lipschitz on the corresponding set. -/
theorem X1_lipschitzOnWith_conj {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    {L : ℝ≥0} (hf : ∀ x ∈ s, ∀ y ∈ s, len (f x - f y) ≤ (L : ℝ) * len (x - y)) :
    LipschitzOnWith L
      ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘ f ∘ (EuclideanSpace.equiv (Fin n) ℝ))
      ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' s) := by
  set e := (EuclideanSpace.equiv (Fin n) ℝ).symm with he
  have key : ∀ w, ‖e w‖ = len w := fun w => (PLaplace.len_eq_euclideanNorm w).symm
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖e (f (e.symm a)) - e (f (e.symm b))‖ = ‖e (f (e.symm a) - f (e.symm b))‖ := by
        rw [map_sub]
    _ = len (f (e.symm a) - f (e.symm b)) := key _
    _ ≤ (L : ℝ) * len (e.symm a - e.symm b) := hf _ ha _ hb
    _ = (L : ℝ) * ‖a - b‖ := by
        rw [← key, map_sub, e.apply_symm_apply, e.apply_symm_apply]

/-- A map that is Lipschitz on `s` for the Euclidean length is Lipschitz on `s` for the sup
norm of `Fin n → ℝ`, with some constant. -/
theorem X1_exists_lipschitzOnWith {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} {L : ℝ≥0}
    (hf : ∀ x ∈ s, ∀ y ∈ s, len (f x - f y) ≤ (L : ℝ) * len (x - y)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  have hg := X1_lipschitzOnWith_conj hf
  have H := ((EuclideanSpace.equiv (Fin n) ℝ).lipschitzWith.comp_lipschitzOnWith hg).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.lipschitzWith.lipschitzOnWith
    (s := s) (fun x hx => by
      rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact hx)
  have hfun : ((EuclideanSpace.equiv (Fin n) ℝ) ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ f ∘
      (EuclideanSpace.equiv (Fin n) ℝ)) ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm = f := by
    funext x
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun] at H
  exact ⟨_, H⟩

/-- A map that is Lipschitz on `s` (sup norm) sends null subsets of `s` to null sets. -/
theorem X1_volume_image_eq_zero {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} {K : ℝ≥0} (hf : LipschitzOnWith K f s) {N : Set (Fin n → ℝ)}
    (hN : N ⊆ s) (hN0 : volume N = 0) : volume (f '' N) = 0 := by
  have h := (hf.mono hN).hausdorffMeasure_image_le (d := (Fintype.card (Fin n) : ℝ))
    (Nat.cast_nonneg _)
  simp only [hausdorffMeasure_pi_real, hN0, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

/-- If `f` is `L`-Lipschitz for the Euclidean length on a neighbourhood of `y` and has
derivative `D` at `y`, then `D` is bounded by `L` for the Euclidean length. -/
theorem X1_len_apply_le {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    {L : ℝ≥0} (hf : ∀ x ∈ s, ∀ y ∈ s, len (f x - f y) ≤ (L : ℝ) * len (x - y))
    {y : Fin n → ℝ} (hs : s ∈ 𝓝 y) {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hD : HasFDerivAt f D y) (v : Fin n → ℝ) : len (D v) ≤ (L : ℝ) * len v := by
  set e := EuclideanSpace.equiv (Fin n) ℝ with he
  have key : ∀ w, ‖e.symm w‖ = len w := fun w => (PLaplace.len_eq_euclideanNorm w).symm
  have hD' : HasFDerivAt f D (e (e.symm y)) := by simpa using hD
  have H := (e.symm.hasFDerivAt (x := f (e (e.symm y)))).comp (e.symm y)
    (hD'.comp (e.symm y) e.hasFDerivAt)
  have hs' : e ⁻¹' s ∈ 𝓝 (e.symm y) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  have hb := H.le_of_lipschitzOn hs' (X1_lipschitzOnWith_conj hf)
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ hb (e.symm v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply,
    key, key] at h3
  exact h3

/-- The coordinate Jacobian matrix of `f` at `y` is the matrix of `fderiv ℝ f y`. -/
theorem X1_jacobian_eq_toMatrix' {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) :
    (Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix' ((fderiv ℝ f y : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  ext i j
  rfl

/-- A property holding a.e. on a measurable set `s` holds everywhere on a measurable subset
`G ⊆ s` of full measure in `s`. Applied to the last clause of `jacobian_inverse_ae` (with
`s = Ψ.source`), it gives a measurable good set on which all the a.e. clauses hold. -/
theorem X1_exists_measurable_good_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {P : α → Prop} (hs : MeasurableSet s) (hP : ∀ᵐ y ∂(μ.restrict s), P y) :
    ∃ G ⊆ s, MeasurableSet G ∧ μ (s \ G) = 0 ∧ ∀ y ∈ G, P y := by
  rw [ae_restrict_iff' hs, ae_iff] at hP
  set T := toMeasurable μ {y | ¬(y ∈ s → P y)} with hT
  have hT0 : μ T = 0 := by rw [hT, measure_toMeasurable]; exact hP
  refine ⟨s \ T, Set.sdiff_subset, hs.diff (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · refine measure_mono_null (fun y hy => ?_) hT0
    by_contra hyT
    exact hy.2 ⟨hy.1, hyT⟩
  · intro y hy
    by_contra hPy
    exact hy.2 (subset_toMeasurable _ _ (fun h => hPy (h hy.1)))

end X1Helpers

/-- A bi-Lipschitz chart and its inverse send null subsets of their sources to null sets; the
Jacobian entries of `Ψ` are measurable and those of `DΨ⁻¹(Ψ y)`, the Jacobian of `Ψ.symm` at
`Ψ y`, a.e. measurable in `y` on the source;
a.e. on the source both maps are differentiable, the two Jacobians are mutually inverse and
bounded in Euclidean operator norm by `L₁`, `L₂`. -/
theorem jacobian_inverse_ae {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) :
    let J : ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun f y => Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i
    (∀ N : Set (Fin n → ℝ), N ⊆ Ψ.source → volume N = 0 → volume (Ψ '' N) = 0) ∧
    (∀ N : Set (Fin n → ℝ), N ⊆ Ψ.target → volume N = 0 → volume (Ψ.symm '' N) = 0) ∧
    (∀ i j : Fin n, Measurable (fun y => J Ψ y i j) ∧
      AEMeasurable (fun y => J Ψ.symm (Ψ y) i j) (volume.restrict Ψ.source)) ∧
    ∀ᵐ y ∂(volume.restrict Ψ.source), DifferentiableAt ℝ Ψ y ∧
      DifferentiableAt ℝ Ψ.symm (Ψ y) ∧
      J Ψ.symm (Ψ y) * J Ψ y = 1 ∧
      J Ψ y * J Ψ.symm (Ψ y) = 1 ∧
      (∀ v : Fin n → ℝ, len (J Ψ y *ᵥ v) ≤ (L₁ : ℝ) * len v) ∧
      ∀ v : Fin n → ℝ, len (J Ψ.symm (Ψ y) *ᵥ v) ≤ (L₂ : ℝ) * len v := by
  intro J
  obtain ⟨h1, h2⟩ := h
  have hJ : ∀ f y, J f y = LinearMap.toMatrix'
      ((fderiv ℝ f y : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
    fun f y => X1_jacobian_eq_toMatrix' f y
  obtain ⟨K₁, hK₁⟩ := X1_exists_lipschitzOnWith h1
  obtain ⟨K₂, hK₂⟩ := X1_exists_lipschitzOnWith h2
  have null2 : ∀ N : Set (Fin n → ℝ), N ⊆ Ψ.target → volume N = 0 →
      volume (Ψ.symm '' N) = 0 :=
    fun N hN hN0 => X1_volume_image_eq_zero hK₂ hN hN0
  refine ⟨fun N hN hN0 => X1_volume_image_eq_zero hK₁ hN hN0, null2, fun i j => ⟨?_, ?_⟩, ?_⟩
  · change Measurable fun y => fderiv ℝ Ψ y (Pi.single j 1) i
    exact (measurable_fderiv_apply_const ℝ Ψ (Pi.single j 1)).eval
  · change AEMeasurable (fun y => fderiv ℝ Ψ.symm (Ψ y) (Pi.single j 1) i) _
    exact (measurable_fderiv_apply_const ℝ Ψ.symm (Pi.single j 1)).eval.comp_aemeasurable
      (Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet)
  have hd1 : ∀ᵐ y ∂volume, y ∈ Ψ.source → DifferentiableAt ℝ Ψ y := by
    filter_upwards [hK₁.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy hys
    exact (hy hys).differentiableAt (Ψ.open_source.mem_nhds hys)
  have hd2 : ∀ᵐ z ∂volume, z ∈ Ψ.target → DifferentiableAt ℝ Ψ.symm z := by
    filter_upwards [hK₂.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzt
    exact (hz hzt).differentiableAt (Ψ.open_target.mem_nhds hzt)
  have hd2' : ∀ᵐ y ∂volume, y ∈ Ψ.source → DifferentiableAt ℝ Ψ.symm (Ψ y) := by
    rw [ae_iff] at hd2 ⊢
    refine measure_mono_null ?_ (null2 _ ?_ hd2)
    · intro y hy
      simp only [Set.mem_ofPred_eq, not_imp] at hy
      exact ⟨Ψ y, fun hz => hy.2 (hz (Ψ.map_source hy.1)), Ψ.left_inv hy.1⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq, not_imp] at hz
      exact hz.1
  rw [ae_restrict_iff' Ψ.open_source.measurableSet]
  filter_upwards [hd1, hd2'] with y hy1 hy2 hys
  have hD1 := (hy1 hys).hasFDerivAt
  have hD2 := (hy2 hys).hasFDerivAt
  have comp1 : (fderiv ℝ Ψ.symm (Ψ y)).comp (fderiv ℝ Ψ y) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have H := hD2.comp y hD1
    have H' : HasFDerivAt (Ψ.symm ∘ Ψ) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y :=
      (hasFDerivAt_id y).congr_of_eventuallyEq (Ψ.eventually_left_inverse hys)
    exact H.unique H'
  have comp2 : (fderiv ℝ Ψ y).comp (fderiv ℝ Ψ.symm (Ψ y)) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have hD1' : HasFDerivAt Ψ (fderiv ℝ Ψ y) (Ψ.symm (Ψ y)) := by
      rw [Ψ.left_inv hys]
      exact hD1
    have H := hD1'.comp (Ψ y) hD2
    have H' : HasFDerivAt (Ψ ∘ Ψ.symm) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (Ψ y) :=
      (hasFDerivAt_id (Ψ y)).congr_of_eventuallyEq (Ψ.eventually_right_inverse' hys)
    exact H.unique H'
  refine ⟨hy1 hys, hy2 hys, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [hJ, hJ, ← LinearMap.toMatrix'_comp, ← ContinuousLinearMap.toLinearMap_comp, comp1,
      ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  · rw [hJ, hJ, ← LinearMap.toMatrix'_comp, ← ContinuousLinearMap.toLinearMap_comp, comp2,
      ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  · rw [hJ, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
    exact X1_len_apply_le h1 (Ψ.open_source.mem_nhds hys) hD1 v
  · rw [hJ, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
    exact X1_len_apply_le h2 (Ψ.open_target.mem_nhds (Ψ.map_source hys)) hD2 v

end PLaplace

end
