/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasBundleIsoSobolev
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasPseudodifferential
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The specified atlas and native Sobolev domains

Public module ID: M0266.

Extend the original smooth fiber isomorphism using its two actual Sobolev
bounds. The inverse uses the original smooth inverse on its dense core.
The result retains both supplied presentations at every real order, including
the actual H1 domain used in the graded Fredholm comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.SmoothComplexBundleAtlas

open Bundle ComplexBundle
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]

private theorem exists_continuousLinearEquiv_of_common_completion
    {U V X Y Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (σ : U ≃ₗ[ℂ] V) (i : U →ₗ[ℂ] X) (j : V →ₗ[ℂ] Z) (u : U → Y)
    (f : Y ≃L[ℂ] Z) (hi : DenseRange i) (hj : DenseRange j)
    (hforward : ∃ c, ∀ v, ‖j (σ v)‖ ≤ c * ‖i v‖)
    (hbackward : ∃ c, ∀ v, ‖i (σ.symm v)‖ ≤ c * ‖j v‖)
    (h : ∀ x, f (u x) = j (σ x)) :
    ∃ g : X ≃L[ℂ] Y, ∀ x, g (i x) = u x := by
  let e := σ.extend i j hi hforward hj hbackward
  refine ⟨e.trans f.symm, fun x ↦ ?_⟩
  have hx := σ.extend_eq i j hi hforward hj hbackward x
  exact (congrArg f.symm (hx.trans (h x).symm)).trans (f.symm_apply_apply _)

/-- The actual smooth conjugation extends between the two specified Sobolev domains. -/
theorem exists_sobolev_equiv_native
    (A : SmoothComplexBundleAtlas (n := n) E) (L : AtlasBundlePresentation A)
    (N : SmoothFiniteComplexBundle (n := n) M)
    (K : SmoothBundlePresentation (n := n) (r := N.rank) N.Fiber) (s : ℝ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    ∀ (e : Iso E N.Fiber)
      (he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N.Fiber)
        e.toHom.linearMap)
      (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) A
        e.symm.toHom.linearMap),
      let S := (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N.Fiber)
        e he hi).trans (nativeSmoothSectionLinearEquiv N.Fiber)
      ∃ Φ : L.SobolevSpace s ≃L[ℂ] K.SobolevSpace s,
        ∀ u : A.smoothSections, Φ (L.smoothToSobolev s u) = K.smoothToSobolev s (S u) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro e he hi S
  let B := nativeSmoothComplexBundleAtlas (n := n) (r := N.rank) N.Fiber
  let Sa := atlasSmoothSectionEquiv A B e he hi
  let Nₐ := K.nativeAtlasSobolevEquiv s
  let i := L.smoothToSobolev s
  let j := K.toAtlasBundlePresentation.smoothToSobolev s
  let u (v : A.smoothSections) := K.smoothToSobolev s (S v)
  have h₁ : DenseRange i := L.denseRange_smoothToSobolev s
  have h₂ : DenseRange j := K.toAtlasBundlePresentation.denseRange_smoothToSobolev s
  let complete := exists_continuousLinearEquiv_of_common_completion
    Sa i j u Nₐ.toContinuousLinearEquiv h₁ h₂
  obtain ⟨C, _, hC⟩ := exists_atlasSmoothSectionEquiv_sobolev_comparison
    A B e he hi L K.toAtlasBundlePresentation s
  refine complete ⟨C, fun v ↦ (hC v).1⟩ ⟨C, ?_⟩ ?_
  · intro v
    have h := (hC (Sa.symm v)).2
    exact h.trans_eq (congrArg (fun w ↦ C * ‖j w‖) (Sa.apply_symm_apply v))
  · intro v
    let native := nativeSmoothSectionLinearEquiv (n := n) (r := N.rank) N.Fiber
    have h := K.nativeAtlasSobolevEquiv_smoothToSobolev s (S v)
    exact h.trans (congrArg j (native.symm_apply_apply (Sa v)))

end AtiyahSinger.SmoothComplexBundleAtlas
