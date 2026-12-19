/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AtiyahSinger.Analysis.EvenDimensionalTwistedSpinIndex
public import LeanPool.AtiyahSinger.Analysis.FullSymbolCohomologicalIndexTheorem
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

-- The index statements are adapted from Alpha Squared Labs and Codex's Apache-2.0 specification.
open AtiyahSinger AtiyahSinger.ComplexBundle MeasureTheory
open scoped BigOperators Manifold ContDiff TensorProduct

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  tangentBundleFullChartedSpace tangentBundle_full_isManifold

public theorem problem_elliptic_atlas_index.{u, v, w, a, b} :
  ∀
    {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {E : M → Type v} {F : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas.{a, u, v} (n := n) E}
    {B : SmoothComplexBundleAtlas.{b, u, w} (n := n) F}
    {m : ℝ} (P : AtlasPseudodifferentialOperator A B m) (hi : P.IsElliptic),
      P.toLinearMap.index = cotangentTopologicalIndex n M (P.fullSymbolKClass hi) :=
  AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_cotangentTopologicalIndex_fullSymbol

public theorem problem_elliptic_native_index.{u, v, w} :
  ∀
    {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {r q : ℕ} {E : M → Type v} {F : M → Type w}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    [IsSmoothComplexBundle (n := n) (r := q) F]
    {m : ℝ} (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m)
    (hi : P.IsElliptic),
      P.toLinearMap.index = cotangentTopologicalIndex n M (P.fullSymbolKClass hi) :=
  AtiyahSinger.PseudodifferentialOperator.index_eq_cotangentTopologicalIndex_fullSymbol

public theorem problem_differential_index.{u, v, w} :
  ∀ {n r q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {E : M → Type v} {F : M → Type w}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    [IsSmoothComplexBundle (n := n) (r := q) F]
    {m : ℕ} (P : DifferentialOperator (n := n) (r := r) (q := q) E F m)
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (R : QuantizationPresentation (n := n) (r := r) (q := q) E F) (hP : P.IsElliptic),
      P.analyticIndex hP = cotangentTopologicalIndex n M (P.symbolKClass μ R hP) :=
  AtiyahSinger.DifferentialOperator.index_eq_cotangentTopologicalIndex

public theorem problem_atlas_tangent_characteristic_number.{a, b} :
  ∀
    {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {E : M → Type} {F : M → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas.{a, 0, 0} (n := n) E}
    {B : SmoothComplexBundleAtlas.{b, 0, 0} (n := n) F}
    {m : ℝ} (P : AtlasPseudodifferentialOperator A B m) (hi : P.IsElliptic),
      ((P.toLinearMap.index : ℤ) : ℚ) =
        (-1 : ℚ) ^ n * compactSupportLocallyFinitePairing ℚ
          (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (2 * n)
          (cotangentIndexCharacteristicClass (P.fullSymbolKClass hi))
          (rationalTangentFundamentalClass (n := n) (M := M)) :=
  AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_tangent_characteristic_number_fullSymbol

public theorem problem_native_tangent_characteristic_number :
  ∀
    {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {r q : ℕ} {E : M → Type} {F : M → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    [IsSmoothComplexBundle (n := n) (r := q) F]
    {m : ℝ} (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m)
    (hi : P.IsElliptic),
      ((P.toLinearMap.index : ℤ) : ℚ) =
        (-1 : ℚ) ^ n * compactSupportLocallyFinitePairing ℚ
          (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (2 * n)
          (cotangentIndexCharacteristicClass (P.fullSymbolKClass hi))
          (rationalTangentFundamentalClass (n := n) (M := M)) :=
  AtiyahSinger.PseudodifferentialOperator.index_eq_tangent_characteristic_number_fullSymbol

public theorem problem_atlas_base_characteristic_number.{a, b} :
  ∀
    {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {E : M → Type} {F : M → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas.{a, 0, 0} (n := n) E}
    {B : SmoothComplexBundleAtlas.{b, 0, 0} (n := n) F}
    (O : HomologicalOrientation n M)
    {m : ℝ} (P : AtlasPseudodifferentialOperator A B m) (hi : P.IsElliptic),
      ((P.toLinearMap.index : ℤ) : ℚ) =
        (-1 : ℚ) ^ (n * (n + 1) / 2) * compactManifoldCohomologyIntegral O
          (cotangentBaseIndexCharacteristicClass O (P.fullSymbolKClass hi)) :=
  AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number_fullSymbol

public theorem problem_native_base_characteristic_number :
  ∀
    {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {r q : ℕ} {E : M → Type} {F : M → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    [IsSmoothComplexBundle (n := n) (r := q) F]
    (O : HomologicalOrientation n M)
    {m : ℝ} (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ m)
    (hi : P.IsElliptic),
      ((P.toLinearMap.index : ℤ) : ℚ) =
        (-1 : ℚ) ^ (n * (n + 1) / 2) * compactManifoldCohomologyIntegral O
          (cotangentBaseIndexCharacteristicClass O (P.fullSymbolKClass hi)) :=
  AtiyahSinger.PseudodifferentialOperator.index_eq_base_characteristic_number_fullSymbol

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  ComplexBundle.tensorTopology ComplexBundle.isFiniteRank_tensor
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

public theorem problem_twisted_spin_dirac_index.{a} :
  ∀ {m : ℕ} {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
    [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
    {projection : P → M}
    {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}
    (g : SmoothTangentMetric (n := 2 * m) (M := M))
    {W : M → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace Unit W)]
    (B : SmoothComplexBundleAtlas.{a, 0, 0} (n := 2 * m) W)
    (covW : AtlasComplexConnection B),
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m)))) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * m)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m)))) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) ∞
        (EuclideanSpace ℝ (Fin (2 * m)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m)))) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    letI := B.isFiniteRank
    ∀ S : EvenDimensionalSpinInput hP,
      (((S.twistedDiracPlus g B covW).toLinearMap.index : ℤ) : ℚ) =
        compactManifoldCohomologyIntegral (S.homologicalOrientation g)
          (spinDiracCharacteristicClass
            (evenDimensionalTangentHermitianMetric (m := m) (M := M))
            (ComplexBundle.kZeroClass W)) :=
  AtiyahSinger.EvenDimensionalSpinInput.twistedDiracPlus_index
