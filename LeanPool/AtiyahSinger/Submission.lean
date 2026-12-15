/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AtiyahSinger.Topology.SupportedNormalThomCharacter
public import LeanPool.AtiyahSinger.Topology.SupportedThomCharacterCompactification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory Topology
open scoped Bundle ContDiff Manifold TensorProduct

attribute [local instance 2000] NormedField.toNormedCommRing Real.normedCommRing

attribute [local instance] normalBundleTopology complexifiedNormalPullbackTopology
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  t2Space_totalSpace locallyCompactSpace_totalSpace isFiniteRank_pullback

public theorem problem_supportedIntegral_normalChernCharacter_supportedThom :
    ∀ {n N : ℕ} {M : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
      (f : ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) M (EuclideanSpace ℝ (Fin N)) ∞)
      (hf : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
      (g : SmoothTangentMetric (n := n) (M := M))
    (h : ContinuousHermitianMetric (ComplexifiedNormalPullback f)) (r : ℕ)
    (hr : ∀ z : (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M), Module.finrank ℂ
      (ComplexifiedNormalPullback f z) = r)
    (u : CompactSupportKZero (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)) (j : ℕ),
      letI := isFiniteRank_complexifiedNormalPullback f hf
    h.supportedComplexCohomologyThomIntegral r hr (2 * j)
        ((eqToIso (by congr 1; omega) :
            compactSupportCohomology ℚ (TotalSpace Unit (ComplexifiedNormalPullback f))
                (2 * (r + j)) ≅
              compactSupportCohomology ℚ (TotalSpace Unit (ComplexifiedNormalPullback f))
                (2 * j + 2 * r)).hom
          (normalCompactSupportChernCharacterComponent f hf (r + j)
            (h.supportedThomHom u))) =
      ∑ i : Fin (j + 1),
        (-1 : ℚ) ^ (r + (j - i.val)) •
          (eqToIso (by congr 1; omega) :
              compactSupportCohomology ℚ (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (2
                * (j - i.val) + 2 * i.val) ≅
                compactSupportCohomology ℚ (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
                  (2 * j)).hom
            (compactSupportCohomologyAction ℚ (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
              M) (2 * (j - i.val)) (2 * i.val)
              (inverseToddClassComponent (ComplexifiedNormalPullback f) h (j - i.val))
              (g.tangentCompactSupportChernCharacterComponent i.val u)) :=
  _root_.AtiyahSinger.supportedIntegral_normalChernCharacter_supportedThom

public theorem problem_supportedIntegral_chernCharacter_of_compactification.{u} :
    ∀ {X Y : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    {F : Y → Type u} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (hE : ContinuousHermitianMetric E) (_hF : ContinuousHermitianMetric F)
    (r : ℕ) (hrE : ∀ x, Module.finrank ℂ (E x) = r)
    (_hrF : ∀ y, Module.finrank ℂ (F y) = r)
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (_e : ComplexBundle.Iso E ((f : X → Y) *ᵖ F))
    (χX : ∀ k, CompactSupportKZero X → compactSupportCohomology ℚ X (2 * k))
    (χE : ∀ k, CompactSupportKZero (TotalSpace Unit E) →
      compactSupportCohomology ℚ (TotalSpace Unit E) (2 * k))
    (_hχX : ∀ k u, compactSupportCohomologyToOnePoint ℚ X (2 * k) (χX k u) =
      reducedChernCharacterComponent (OnePoint.infty : OnePoint X) k u)
    (_hχE : ∀ k u, compactSupportCohomologyToOnePoint ℚ (TotalSpace Unit E) (2 * k)
      (χE k u) = reducedChernCharacterComponent
        (OnePoint.infty : OnePoint (TotalSpace Unit E)) k u)
    (u : CompactSupportKZero X) (j : ℕ)
    (_hdetect : Function.Injective (fun a : compactSupportCohomology ℚ X (2 * j) ↦
      compactSupportCohomologyToOrdinary ℚ Y (2 * j)
        (compactSupportCohomologyOpenExtension ℚ f hf (2 * j) a))),
      hE.supportedComplexCohomologyThomIntegral r hrE (2 * j)
        ((eqToIso (by congr 1; omega) :
            compactSupportCohomology ℚ (TotalSpace Unit E) (2 * (r + j)) ≅
              compactSupportCohomology ℚ (TotalSpace Unit E) (2 * j + 2 * r)).hom
          (χE (r + j) (hE.supportedThomHom u))) =
      ∑ i : Fin (j + 1), (-1 : ℚ) ^ (r + (j - i.val)) •
        (eqToIso (by congr 1; omega) :
            compactSupportCohomology ℚ X (2 * (j - i.val) + 2 * i.val) ≅
              compactSupportCohomology ℚ X (2 * j)).hom
          (compactSupportCohomologyAction ℚ X (2 * (j - i.val)) (2 * i.val)
            (inverseToddClassComponent E hE (j - i.val)) (χX i.val u)) :=
  _root_.AtiyahSinger.supportedIntegral_chernCharacter_of_compactification

public theorem problem_compactSupportCohomologyToOnePoint_normal_bijective :
    ∀ {n N : ℕ} {M : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
      (f : ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) M (EuclideanSpace ℝ (Fin N)) ∞)
      (hf : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
      (R : Type) [CommRing R] (k : ℕ),
      letI := isFiniteRank_complexifiedNormalPullback f hf
    Function.Bijective
      (compactSupportCohomologyToOnePoint R
        (TotalSpace Unit (ComplexifiedNormalPullback f)) k) :=
  _root_.AtiyahSinger.compactSupportCohomologyToOnePoint_normal_bijective
