/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SobolevAdjointCoordinateIndex

/-!
# The Fredholm index pair of the two Sobolev conjugates

The conjugates of an elliptic order-one operator and its literal metric adjoint
are Fredholm and have opposite indices in the supplied Sobolev coordinates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  {F : M → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

variable [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT2 : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MeasurableSpace M] [hBorel : BorelSpace M]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  {μ : Measure M} [hμ : IsSmoothPositiveMeasure (n := n) μ]

include hM hT2 hSC hC hBorel hE hF hμ

namespace PseudodifferentialOperator

/-- The Fredholm property and index sum of the given coordinate conjugates. -/
def HasSobolevAdjointCoordinateIndexPair
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F)
    {X Y Xa Ya : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Xa] [NormedSpace ℂ Xa]
    [NormedAddCommGroup Ya] [NormedSpace ℂ Ya]
    (Φ : A.SobolevSpace 1 ≃L[ℂ] X) (Ψ : B.SobolevSpace 0 ≃L[ℂ] Y)
    (Φa : B.SobolevSpace 1 ≃L[ℂ] Xa) (Ψa : A.SobolevSpace 0 ≃L[ℂ] Ya) : Prop :=
    let T : X →L[ℂ] Y := Ψ.toContinuousLinearMap.comp
      ((P.sobolevRealization A B 1 0 (by norm_num)).comp Φ.symm.toContinuousLinearMap)
    let Ta : Xa →L[ℂ] Ya := Ψa.toContinuousLinearMap.comp
      (((P.metricFormalAdjoint h k).sobolevRealization B A 1 0 (by norm_num)).comp
        Φa.symm.toContinuousLinearMap)
    (T.IsFredholm ∧ Ta.IsFredholm) ∧ T.index + Ta.index = 0

/-- Ellipticity of the original operator gives the indicated pair of Fredholm indices. -/
theorem hasSobolevAdjointCoordinateIndexPair
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F)
    (hP : P.IsElliptic)
    {X Y Xa Ya : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Xa] [NormedSpace ℂ Xa]
    [NormedAddCommGroup Ya] [NormedSpace ℂ Ya]
    (Φ : A.SobolevSpace 1 ≃L[ℂ] X) (Ψ : B.SobolevSpace 0 ≃L[ℂ] Y)
    (Φa : B.SobolevSpace 1 ≃L[ℂ] Xa) (Ψa : A.SobolevSpace 0 ≃L[ℂ] Ya) :
    P.HasSobolevAdjointCoordinateIndexPair A B h k Φ Ψ Φa Ψa := by
  have pair := P.isFredholm_and_index_eq_of_sobolev_coordinates_with_metricFormalAdjoint
    A B h k hP Φ Ψ Φa Ψa
  exact ⟨⟨pair.1.1, pair.2.1.1⟩, pair.2.2⟩

/-- The native first-order and zero-order Sobolev realizations have opposite indices. -/
def HasSobolevAdjointNativeIndexPair
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F) : Prop :=
  let T := P.sobolevRealization A B 1 0 (by norm_num)
  let Ta := (P.metricFormalAdjoint h k).sobolevRealization B A 1 0 (by norm_num)
  (T.IsFredholm ∧ Ta.IsFredholm) ∧ T.index + Ta.index = 0

/-- The original native realizations of an elliptic cutoff and its adjoint are Fredholm. -/
theorem hasSobolevAdjointNativeIndexPair
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F)
    (hP : P.IsElliptic) : P.HasSobolevAdjointNativeIndexPair A B h k := by
  have pair := P.hasSobolevAdjointCoordinateIndexPair A B h k hP
    (ContinuousLinearEquiv.refl ℂ (A.SobolevSpace 1))
    (ContinuousLinearEquiv.refl ℂ (B.SobolevSpace 0))
    (ContinuousLinearEquiv.refl ℂ (B.SobolevSpace 1))
    (ContinuousLinearEquiv.refl ℂ (A.SobolevSpace 0))
  simpa [HasSobolevAdjointNativeIndexPair, HasSobolevAdjointCoordinateIndexPair] using pair

end PseudodifferentialOperator

omit hM hT2 hSC hC hBorel hE hF hμ in
/-- Conjugating a Fredholm operator by continuous linear equivalences preserves its index. -/
theorem isFredholm_and_index_eq_of_coordinate_conjugate {Source Target X Y : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Φ : Source ≃L[ℂ] X) (Ψ : Target ≃L[ℂ] Y)
    (T : Source →L[ℂ] Target) (hT : T.IsFredholm) :
    let conjugate := Ψ.toContinuousLinearMap.comp (T.comp Φ.symm.toContinuousLinearMap)
    conjugate.IsFredholm ∧ conjugate.index = T.index := by
  intro conjugate
  refine ⟨Ψ.isFredholm.comp (hT.comp Φ.symm.isFredholm), ?_⟩
  symm
  exact index_eq_of_linearEquiv T.toLinearMap conjugate.toLinearMap Φ.toLinearEquiv
    Ψ.toLinearEquiv (fun u ↦ by simp [conjugate])

section CoordinateIndexPair

variable {Source Target ReverseSource ReverseTarget X Y Xa Ya : Type*}
  [NormedAddCommGroup Source] [NormedSpace ℂ Source]
  [NormedAddCommGroup Target] [NormedSpace ℂ Target]
  [NormedAddCommGroup ReverseSource] [NormedSpace ℂ ReverseSource]
  [NormedAddCommGroup ReverseTarget] [NormedSpace ℂ ReverseTarget]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Xa] [NormedSpace ℂ Xa] [NormedAddCommGroup Ya] [NormedSpace ℂ Ya]

/-- Fredholmness and index cancellation for two operators in their prescribed coordinates. -/
def HasNativeCoordinateConjugateIndexPair
    (Φ : Source ≃L[ℂ] X) (Ψ : Target ≃L[ℂ] Y)
    (Φa : ReverseSource ≃L[ℂ] Xa) (Ψa : ReverseTarget ≃L[ℂ] Ya)
    (T : Source →L[ℂ] Target) (Ta : ReverseSource →L[ℂ] ReverseTarget) : Prop :=
  let conjugate := Ψ.toContinuousLinearMap.comp (T.comp Φ.symm.toContinuousLinearMap)
  let conjugateAdjoint := Ψa.toContinuousLinearMap.comp (Ta.comp Φa.symm.toContinuousLinearMap)
  (conjugate.IsFredholm ∧ conjugateAdjoint.IsFredholm) ∧
    conjugate.index + conjugateAdjoint.index = 0

omit hM hT2 hSC hC hBorel hE hF hμ in
/-- The two native Fredholm indices retain their sum under their coordinate equivalences. -/
theorem hasNativeCoordinateConjugateIndexPair
    (Φ : Source ≃L[ℂ] X) (Ψ : Target ≃L[ℂ] Y)
    (Φa : ReverseSource ≃L[ℂ] Xa) (Ψa : ReverseTarget ≃L[ℂ] Ya)
    (T : Source →L[ℂ] Target) (Ta : ReverseSource →L[ℂ] ReverseTarget)
    (hT : T.IsFredholm) (hTa : Ta.IsFredholm) (hIndex : T.index + Ta.index = 0) :
    HasNativeCoordinateConjugateIndexPair Φ Ψ Φa Ψa T Ta := by
  have forward := isFredholm_and_index_eq_of_coordinate_conjugate Φ Ψ T hT
  have reverse := isFredholm_and_index_eq_of_coordinate_conjugate Φa Ψa Ta hTa
  exact ⟨⟨forward.1, reverse.1⟩,
    (congrArg₂ (fun (a b : ℤ) ↦ a + b) forward.2 reverse.2).trans hIndex⟩

end CoordinateIndexPair

end AtiyahSinger
