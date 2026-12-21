/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ComplexificationBundle
public import LeanPool.AtiyahSinger.Topology.ComplexificationThomClass
public import LeanPool.AtiyahSinger.Topology.CompactBaseCohomologyThom
public import LeanPool.AtiyahSinger.Topology.RationalCohomologyOrientation

/-!
# Integrating the original real double Thom cup

Public module ID: M1739.

The real bundle has its given locally positive orientation and its original
metric topology. The complexified bundle has the original ReIm total topology
and any specified continuous Hermitian metric. The original ReIm fiber
comparison determines the whole relative Thom cup by normalized uniqueness.
Applying the original compact-base Thom inverse preserves this normalization,
including the orientation sign and any specified ordinary base coefficient.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory ComplexBundle
open scoped TensorProduct

universe u

variable {m : ℕ} {X : Type u} [TopologicalSpace X]
  (E : X → Type u) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (2 * m))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * m))) E]
  (o : ∀ x, Orientation ℝ (E x) (Fin (2 * m)))
  (ho : IsLocallyCompatibleBundleOrientation (2 * m) E o)
  [T2Space X] [CompactSpace X]

-- Both geometric orientations retain their original native total-space topologies.
/-- The original complex Thom inverse integrates the real double cup with its sign. -/
theorem complexificationCohomologyFiberIntegral_thomCup
    (hV : letI := complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
      ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] E x))
    (hr : ∀ x, Module.finrank ℂ (ℂ ⊗[ℝ] E x) = 2 * m) :
    let F := fun x ↦ ℂ ⊗[ℝ] E x
    letI := complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
    letI := isFiniteRank_complexification (EuclideanSpace ℝ (Fin (2 * m))) E
    letI : ∀ x, NormedAddCommGroup (F x) := hV.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (F x) := hV.fiberInnerProductSpace
    letI : ∀ x, InnerProductSpace ℝ (F x) := hV.realFiberInnerProductSpace
    letI := nativeModelTopology F (EuclideanSpace ℝ (Fin (2 * (2 * m))))
    letI := hV.realNativeFiberBundle (2 * m) hr
    letI := hV.realNativeVectorBundle (2 * m) hr
    letI := hV.realNativeRiemannianBundle (2 * m) hr
    let TE := TotalSpace (EuclideanSpace ℝ (Fin (2 * m))) E
    let TF := TotalSpace (EuclideanSpace ℝ (Fin (2 * (2 * m)))) F
    ∀ (e : ∀ x, F x ≃L[ℝ] E x × E x)
      (_he : ∀ x, (e x).toLinearEquiv = complexificationReIm (E x))
      (q₁ q₂ : C(TF, TE))
      (_hq₁ : ∀ x v, q₁ ⟨x, v⟩ = ⟨x, (e x v).1⟩)
      (_hq₂ : ∀ x v, q₂ ⟨x, v⟩ = ⟨x, (e x v).2⟩),
    let A : Set TF := q₁ ⁻¹' bundleNonzero (2 * m) E
    let B : Set TF := q₂ ⁻¹' bundleNonzero (2 * m) E
    let N := bundleNonzero (2 * (2 * m)) F
    ∀ (hA : IsOpen A) (hB : IsOpen B)
      (hN : Set.MapsTo (ContinuousMap.id TF) N (A ∪ B))
      (p : ℕ) (a : singularCohomology ℚ X p),
      compactSupportCohomologyFiberIntegral ℚ (2 * (2 * m)) F
        (hV.complexCohomologyOrientation (2 * m) hr).rationalization p
        (compactSupportCohomologyClass ℚ TF (cohomologyZeroSectionSupport (2 * (2 * m)) F)
          (p + 2 * (2 * m))
          (relativeSingularCohomologyAction ℚ N p (2 * (2 * m))
            (singularCohomologyPullback ℚ (bundleProjection (2 * (2 * m)) F) p a)
            (cast (congrArg (fun k ↦ ↥(relativeSingularCohomology ℚ N k))
              (show 2 * m + 2 * m = 2 * (2 * m) by omega))
              (relativeSingularCohomologyPullback ℚ (ContinuousMap.id TF) hN (2 * m + 2 * m)
                (relativeSingularCohomologyUnionCup ℚ A B hA hB (2 * m) (2 * m)
                  (relativeSingularCohomologyPullback ℚ q₁ (fun _ hv ↦ hv) (2 * m)
                    (cohomologyThomClass ℚ (2 * m) E
                      (geometricCohomologyOrientation (2 * m) E o ho).rationalization))
                  (relativeSingularCohomologyPullback ℚ q₂ (fun _ hv ↦ hv) (2 * m)
                    (cohomologyThomClass ℚ (2 * m) E
                      (geometricCohomologyOrientation (2 * m) E o ho).rationalization))))))) =
        (-1 : ℚ) ^ m • a := by
  let F := fun x ↦ ℂ ⊗[ℝ] E x
  let := complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
  let := isFiniteRank_complexification (EuclideanSpace ℝ (Fin (2 * m))) E
  let : ∀ x, NormedAddCommGroup (F x) := hV.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := hV.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (F x) := hV.realFiberInnerProductSpace
  let := nativeModelTopology F (EuclideanSpace ℝ (Fin (2 * (2 * m))))
  let := hV.realNativeFiberBundle (2 * m) hr
  let := hV.realNativeVectorBundle (2 * m) hr
  let := hV.realNativeRiemannianBundle (2 * m) hr
  dsimp only
  intro e he q₁ q₂ hq₁ hq₂ hA hB hN p a
  let OC := (hV.complexCohomologyOrientation (2 * m) hr).rationalization
  -- Replace only the actual double cup by the previously normalized original Thom class.
  have hclass := complexificationCohomologyThomClass E o ho hV hr e he q₁ q₂ hq₁ hq₂
    hA hB hN
  rw [hclass, map_smul]
  let classMap := (compactSupportCohomologyClass ℚ
    (TotalSpace (EuclideanSpace ℝ (Fin (2 * (2 * m)))) F)
    (cohomologyZeroSectionSupport (2 * (2 * m)) F) (p + 2 * (2 * m))).hom
  let integrate := compactSupportCohomologyFiberIntegral ℚ (2 * (2 * m)) F OC p
  change integrate (classMap ((-1 : ℚ) ^ m • _)) = _
  refine (congrArg integrate (classMap.map_smul _ _)).trans ?_
  refine (integrate.map_smul _ _).trans ?_
  apply congrArg (((-1 : ℚ) ^ m) • ·)
  -- The remaining representative is exactly the forward map inverted by this integral.
  let t := compactBaseCohomologyThomEquiv ℚ (2 * (2 * m)) F OC p
  change t.symm (t a) = a
  exact t.symm_apply_apply a

end AtiyahSinger
