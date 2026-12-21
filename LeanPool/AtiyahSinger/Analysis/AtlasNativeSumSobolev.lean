/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasNativeSobolevEquivalence
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionBundleSum
public import LeanPool.AtiyahSinger.Analysis.SobolevBundleSum

/-!
# The original atlas domains in a specified native sum

Public module ID: M0267.

Compose the two actual atlas-to-native completion maps with the supplied
smooth bundle sum. The resulting coordinates retain both original atlas
presentations and the same smooth sum, at every real Sobolev order. The
intermediate native presentations are specified, so both parity components
of the cutoff construction can use exactly the same choices.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff

private theorem exists_completed_sum_coordinates {D X₁ X₂ Y₁ Y₂ P Q : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]
    (U : D ≃L[ℂ] X₁ × X₂) (Φ₁ : Y₁ ≃L[ℂ] X₁) (Φ₂ : Y₂ ≃L[ℂ] X₂)
    (input : P → Q → D) (left : P → Y₁) (right : Q → Y₂)
    (hcoordinates : ∀ u v, U (input u v) = (Φ₁ (left u), Φ₂ (right v))) :
    ∃ Φ : D ≃L[ℂ] WithLp 2 (Y₁ × Y₂),
      ∀ u v, Φ (input u v) = WithLp.toLp 2 (left u, right v) := by
  let c := WithLp.prodContinuousLinearEquiv 2 ℂ Y₁ Y₂
  refine ⟨(U.trans (Φ₁.symm.prodCongr Φ₂.symm)).trans c.symm, ?_⟩
  intro u v
  change c.symm ((Φ₁.symm.prodCongr Φ₂.symm) (U (input u v))) = _
  rw [hcoordinates]
  change WithLp.toLp 2 (Φ₁.symm (Φ₁ (left u)), Φ₂.symm (Φ₂ (right v))) = _
  rw [Φ₁.symm_apply_apply, Φ₂.symm_apply_apply]

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
  {E₁ E₂ : M → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace Unit E₁)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace Unit E₂)]

include μ

/-- The specified native sum has the two original atlas Sobolev spaces as its exact coordinates. -/
theorem exists_sobolevEquiv_of_atlas_native_sum
    (A₁ : SmoothComplexBundleAtlas (n := n) E₁) (L₁ : AtlasBundlePresentation A₁)
    (A₂ : SmoothComplexBundleAtlas (n := n) E₂) (L₂ : AtlasBundlePresentation A₂)
    (N₁ N₂ N : SmoothFiniteComplexBundle (n := n) M)
    (K₁ : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber)
    (K₂ : SmoothBundlePresentation (n := n) (r := N₂.rank) N₂.Fiber)
    (K : SmoothBundlePresentation (n := n) (r := N.rank) N.Fiber) (s : ℝ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    ∀ (e₁ : Iso E₁ N₁.Fiber)
      (he₁ : IsSmoothAtlasBundleMap A₁ (nativeSmoothComplexBundleAtlas N₁.Fiber)
        e₁.toHom.linearMap)
      (hi₁ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁.Fiber) A₁
        e₁.symm.toHom.linearMap)
      (e₂ : Iso E₂ N₂.Fiber)
      (he₂ : IsSmoothAtlasBundleMap A₂ (nativeSmoothComplexBundleAtlas N₂.Fiber)
        e₂.toHom.linearMap)
      (hi₂ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₂.Fiber) A₂
        e₂.symm.toHom.linearMap)
      (e : ∀ x, (N₁.Fiber x × N₂.Fiber x) ≃ₗ[ℂ] N.Fiber x)
      (h₁ : IsSmoothBundleMap (n := n) (r := N₁.rank) (q := N.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inl ℂ (N₁.Fiber x) (N₂.Fiber x))))
      (h₂ : IsSmoothBundleMap (n := n) (r := N₂.rank) (q := N.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inr ℂ (N₁.Fiber x) (N₂.Fiber x)))),
      let S₁ := (atlasSmoothSectionEquiv A₁ (nativeSmoothComplexBundleAtlas N₁.Fiber)
        e₁ he₁ hi₁).trans (nativeSmoothSectionLinearEquiv N₁.Fiber)
      let S₂ := (atlasSmoothSectionEquiv A₂ (nativeSmoothComplexBundleAtlas N₂.Fiber)
        e₂ he₂ hi₂).trans (nativeSmoothSectionLinearEquiv N₂.Fiber)
      let S := smoothSectionSumEquiv e h₁ h₂
      ∃ Φ : K.SobolevSpace s ≃L[ℂ] WithLp 2 (L₁.SobolevSpace s × L₂.SobolevSpace s),
        ∀ u v, Φ (K.smoothToSobolev s (S (S₁ u, S₂ v))) =
          WithLp.toLp 2 (L₁.smoothToSobolev s u, L₂.smoothToSobolev s v) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro e₁ he₁ hi₁ e₂ he₂ hi₂ e h₁ h₂ S₁ S₂ S
  -- First complete the two supplied atlas isomorphisms, preserving their smooth values.
  obtain ⟨Φ₁, hΦ₁⟩ := A₁.exists_sobolev_equiv_native L₁ N₁ K₁ s e₁ he₁ hi₁
  obtain ⟨Φ₂, hΦ₂⟩ := A₂.exists_sobolev_equiv_native L₂ N₂ K₂ s e₂ he₂ hi₂
  obtain ⟨U, hU⟩ := exists_sobolevEquiv_of_smoothBundleSum (μ := μ) e h₁ h₂ K₁ K₂ K s
  refine exists_completed_sum_coordinates U Φ₁ Φ₂
    (fun u v ↦ K.smoothToSobolev s (S (S₁ u, S₂ v)))
    (L₁.smoothToSobolev s) (L₂.smoothToSobolev s) ?_
  intro u v
  have hsum := S.symm_apply_apply (S₁ u, S₂ v)
  have h₁proj := congrArg Prod.fst hsum
  have h₂proj := congrArg Prod.snd hsum
  exact (hU _).trans (Prod.ext
    ((congrArg (K₁.smoothToSobolev s) h₁proj).trans (hΦ₁ u).symm)
    ((congrArg (K₂.smoothToSobolev s) h₂proj).trans (hΦ₂ v).symm))

end AtiyahSinger
