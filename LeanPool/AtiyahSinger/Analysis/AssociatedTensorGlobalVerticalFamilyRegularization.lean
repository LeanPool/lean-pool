/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedChartExtensionSupport
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalRemainder
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePresentationSubordinate

/-!
# Global regularization of a specified vertical family

Public module ID: M0153.

A native base partition subordinate to principal charts assembles local
regularizations of the supplied sphere pieces with one common parameter.
The full vertical operator is the sum of the unregularized local maps and
a supported residual carrying the literal difference from the sphere family.
The cutoff PDOs approximate the local-map sum in the supplied H¹-to-H⁰
operator norm, with cutoffs, coordinate maps and constants fixed before
the positive parameter. Their complete symbols and the residual support
and fiber formulas remain part of the conclusion.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

private theorem norm_sum_error_le {𝓔 : Type*} [NormedAddCommGroup 𝓔] {ι : Type*} [Fintype ι]
    (f g : ι → 𝓔) (c : ι → ℝ) (ε : ℝ)
    (h : ∀ i, ‖f i - g i‖ ≤ c i * ε) :
    ‖(∑ i, f i) - ∑ i, g i‖ ≤ (∑ i, c i) * ε := by
  calc
    ‖(∑ i, f i) - ∑ i, g i‖ = ‖∑ i, (f i - g i)‖ :=
      congrArg norm (Finset.sum_sub_distrib (s := Finset.univ) f g).symm
    _ ≤ ∑ i, ‖f i - g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, c i * ε := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = (∑ i, c i) * ε := (Finset.sum_mul _ _ _).symm

private theorem sum_realizes_finite_family
    {Outer Inner Source Target Domain Codomain : Type*} [Fintype Outer] [Fintype Inner]
    [AddCommGroup Target] [Module ℂ Target]
    [NormedAddCommGroup Domain] [NormedSpace ℂ Domain]
    [NormedAddCommGroup Codomain] [NormedSpace ℂ Codomain]
    (includeSource : Source → Domain) (includeTarget : Target →ₗ[ℂ] Codomain)
    (R : Outer → Domain →L[ℂ] Codomain) (T : Outer → Inner → Source → Target)
    (h : ∀ k w, R k (includeSource w) = includeTarget (∑ j, T k j w)) (w : Source) :
    (∑ k, R k) (includeSource w) = includeTarget (∑ k, ∑ j, T k j w) :=
  (sum_apply Finset.univ R (includeSource w)).trans
    ((Finset.sum_congr rfl (fun k _ ↦ h k w)).trans
      (map_sum includeTarget (fun k ↦ ∑ j, T k j w) Finset.univ).symm)

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)] [∀ y, Module ℂ (F' y)]
  [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable [T2Space B]


/-- The chart quantizations with one cutoff scale and a bound for their summed error. -/
def HasSummedVerticalChartRegularization {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (Qε : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
      (U : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))))
      (Rε : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0),
      (∀ k j, (Qε k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) ∧
      (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) ∧
      (∀ w, Rε (Li.smoothToSobolev 1 w) =
        Lo.smoothToSobolev 0 (∑ k, ∑ j, (Qε k j).toLinearMap w)) ∧ ‖Rε - R‖ ≤ K * ε

private theorem hasSummedVerticalChartRegularization_of_piecewise {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (Tj : Outer → Inner → A.smoothSections →ₗ[ℂ] B.smoothSections)
    (Rj : Outer → Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (hRj : ∀ k w, Rj k (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (∑ j, Tj k j w))
    (hpositive : ∀ k, HasFiniteChartPDORegularization Li Lo rankIn rankOut (I k) (O k)
      (Rj k) (symbol k)) :
    ∃ R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0,
      (∀ w, R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (∑ k, ∑ j, Tj k j w)) ∧
      HasSummedVerticalChartRegularization Li Lo rankIn rankOut I O symbol R := by
  classical
  refine ⟨∑ k, Rj k, sum_realizes_finite_family
    (Source := A.smoothSections) (Target := B.smoothSections)
    (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0) Rj (fun k j w ↦ Tj k j w) hRj, ?_⟩
  delta HasFiniteChartPDORegularization at hpositive
  choose Kj hKj hbound using hpositive
  refine ⟨∑ k, Kj k, Finset.sum_nonneg (fun k _ ↦ hKj k), ?_⟩
  intro ε hε hεone
  choose Qε U Rε hQε hU hRε herror using fun k ↦ hbound k ε hε hεone
  refine ⟨Qε, U, ∑ k, Rε k, hQε, hU, ?_, ?_⟩
  · exact sum_realizes_finite_family (Source := A.smoothSections) (Target := B.smoothSections)
      (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0) Rε (fun k j w ↦ (Qε k j).toLinearMap w) hRε
  · exact norm_sum_error_le (𝓔 := (Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)) (ι := Outer)
      Rε Rj Kj ε herror

/-- The local vertical limits, summed Sobolev comparison, and exact global residual. -/
def HasVerticalGlobalFamilyRealization {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (original : ∀ (_k : Outer) j, SymbolFunction m (rankIn j) (rankOut j))
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (support : Outer → Inner → Set (EuclideanSpace ℝ (Fin m)))
    (value : Outer → Inner → A.smoothSections → B.smoothSections → Prop)
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (residualSupport residualValue : Outer → A.smoothSections → B.smoothSections → Prop) : Prop :=
  ∃ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections),
    (∀ k j w z, I k j w z = localize k j w z) ∧
    (∀ k j v z, (O k j v).val z = extend k j v z) ∧
    ∃ (Tj : Outer → Inner → A.smoothSections →ₗ[ℂ] B.smoothSections)
      (R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0),
      (∀ k, HasQuantizedVerticalFamilyValues (fun j w ↦ Tj k j w) (fun j v ↦ O k j v)
        (fun j w v ↦ ∀ z, quantize (original k j) (I k j w) z = v z)
        (fun j v ↦ tsupport v ⊆ support k j) (value k)) ∧
      (∀ w, R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (∑ k, ∑ j, Tj k j w)) ∧
      ∃ W : Outer → A.smoothSections →ₗ[ℂ] B.smoothSections,
        V = (∑ k, ∑ j, Tj k j) + ∑ k, W k ∧
        (∀ k w, residualSupport k w (W k w)) ∧ (∀ k w, residualValue k w (W k w)) ∧
        HasSummedVerticalChartRegularization Li Lo rankIn rankOut I O symbol R

private theorem HasVerticalGlobalFamilyRealization.of_piecewise {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    {rankIn rankOut : Inner → ℕ}
    {localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j))}
    {extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z}
    {original : ∀ (_k : Outer) j, SymbolFunction m (rankIn j) (rankOut j)}
    {symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j)}
    {support : Outer → Inner → Set (EuclideanSpace ℝ (Fin m))}
    {value : Outer → Inner → A.smoothSections → B.smoothSections → Prop}
    {V : A.smoothSections →ₗ[ℂ] B.smoothSections}
    {residualSupport residualValue : Outer → A.smoothSections → B.smoothSections → Prop}
    (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections)
    (Tj : Outer → Inner → A.smoothSections →ₗ[ℂ] B.smoothSections)
    (Rj : Outer → Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (W : Outer → A.smoothSections →ₗ[ℂ] B.smoothSections)
    (hI : ∀ k j w z, I k j w z = localize k j w z)
    (hO : ∀ k j v z, (O k j v).val z = extend k j v z)
    (hTj : ∀ k, HasQuantizedVerticalFamilyValues (fun j w ↦ Tj k j w) (fun j v ↦ O k j v)
      (fun j w v ↦ ∀ z, quantize (original k j) (I k j w) z = v z)
      (fun j v ↦ tsupport v ⊆ support k j) (value k))
    (hRj : ∀ k w, Rj k (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (∑ j, Tj k j w))
    (hpositive : ∀ k, HasFiniteChartPDORegularization Li Lo rankIn rankOut (I k) (O k)
      (Rj k) (symbol k))
    (hW : V = (∑ k, ∑ j, Tj k j) + ∑ k, W k)
    (hWzero : ∀ k w, residualSupport k w (W k w))
    (hWvalue : ∀ k w, residualValue k w (W k w)) :
    HasVerticalGlobalFamilyRealization Li Lo rankIn rankOut localize extend original symbol support
      value V residualSupport residualValue := by
  obtain ⟨R, hR, hregularization⟩ :=
    hasSummedVerticalChartRegularization_of_piecewise Li Lo rankIn rankOut I O symbol Tj Rj
      hRj hpositive
  exact ⟨I, O, hI, hO, Tj, R, hTj, hR, W, hW, hWzero, hWvalue, hregularization⟩

private theorem HasVerticalGlobalFamilyRealization.of_local {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    {rankIn rankOut : Inner → ℕ}
    {localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j))}
    {extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z}
    {original : ∀ (_k : Outer) j, SymbolFunction m (rankIn j) (rankOut j)}
    {symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j)}
    {support : Outer → Inner → Set (EuclideanSpace ℝ (Fin m))}
    {value : Outer → Inner → A.smoothSections → B.smoothSections → Prop}
    {V : A.smoothSections →ₗ[ℂ] B.smoothSections}
    {residualSupport residualValue : Outer → A.smoothSections → B.smoothSections → Prop}
    (localData : ∀ k, HasVerticalFamilyRealization Li Lo rankIn rankOut
      (localize k) (extend k) (original k) (symbol k) (support k) (value k))
    (residual : ∀
      (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections)
      (Tj : Outer → Inner → A.smoothSections →ₗ[ℂ] B.smoothSections),
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      (∀ k, HasQuantizedVerticalFamilyValues (fun j w ↦ Tj k j w) (fun j v ↦ O k j v)
        (fun j w v ↦ ∀ z, quantize (original k j) (I k j w) z = v z)
        (fun j v ↦ tsupport v ⊆ support k j) (value k)) →
      ∃ W : Outer → A.smoothSections →ₗ[ℂ] B.smoothSections,
        V = (∑ k, ∑ j, Tj k j) + ∑ k, W k ∧
        (∀ k w, residualSupport k w (W k w)) ∧ (∀ k w, residualValue k w (W k w))) :
    HasVerticalGlobalFamilyRealization Li Lo rankIn rankOut localize extend original symbol support
      value V residualSupport residualValue := by
  classical
  delta HasVerticalFamilyRealization at localData
  choose I O hI hO Tj Rj hTj hRj hpositive using localData
  obtain ⟨W, hW, hWzero, hWvalue⟩ := residual I O Tj hO hTj
  exact HasVerticalGlobalFamilyRealization.of_piecewise Li Lo I O Tj Rj W
    hI hO hTj hRj hpositive hW hWzero hWvalue

/-- The two cutoff families with their original smoothness and support certificates. -/
structure AssociatedVerticalGlobalCutoffFamily
    (N₀ : ℕ) (L₀ : Fin N₀ → AtlasPseudodifferentialPiece A A' 1)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B) where
  /-- The cutoff in the base chart. -/
  baseCutoff : Fin J.size → Fin N₀ → X → ℝ
  /-- The base cutoff is smooth. -/
  baseSmooth : ∀ k j, ContDiff ℝ ∞ (baseCutoff k j)
  /-- The base cutoff has compact support. -/
  baseCompact : ∀ k j, HasCompactSupport (baseCutoff k j)
  /-- The base support lies in the original chart and frame. -/
  baseSupport : ∀ k j, tsupport (baseCutoff k j) ⊆ (J.chart k).target ∩
    (J.chart k).symm ⁻¹' (J.frame k).baseSet
  /-- The base support lies in the specified principal trivialization. -/
  principalSupport : ∀ k j, (J.chart k).symm '' tsupport (baseCutoff k j) ⊆
    (S.trivialization (b k)).baseSet
  /-- The cutoff in the sphere chart. -/
  sphereCutoff : Fin J.size → Fin N₀ → Y → ℝ
  /-- The sphere cutoff is smooth. -/
  sphereSmooth : ∀ k j, ContDiff ℝ ∞ (sphereCutoff k j)
  /-- The sphere cutoff has compact support. -/
  sphereCompact : ∀ k j, HasCompactSupport (sphereCutoff k j)
  /-- The sphere support lies in the original chart and output frame. -/
  sphereSupport : ∀ k j, tsupport (sphereCutoff k j) ⊆ (L₀ j).chart.target ∩
    (L₀ j).chart.symm ⁻¹' (A'.chart (L₀ j).output.frameIndex).baseSet

/-- The summed regularization and exact residual for already chosen local cutoffs. -/
def HasAssociatedVerticalGlobalFamilyCutoffs
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (Q : AtlasPseudodifferentialOperator A A' 1)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (N₀ : ℕ) (L₀ : Fin N₀ → AtlasPseudodifferentialPiece A A' 1)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet) :
    letI := modelTopology V₀ E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI (x : B) : FiniteDimensional ℂ (E x) :=
      VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
    ∀ (_Li : AtlasBundlePresentation AT) (_Lo : AtlasBundlePresentation AT')
      (_cutoffs : AssociatedVerticalGlobalCutoffFamily S E A A' N₀ L₀ J b),
      Prop := by
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
      VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' V Li Lo cutoffs
  let γ := cutoffs.baseCutoff
  let κ := cutoffs.sphereCutoff
  exact
    let Co (k : Fin J.size) (j : Fin N₀) : BundleChartCutoff E (J.chart k) :=
      { J.chartCutoff E k with
        cutoff := γ k j
        smooth_cutoff := cutoffs.baseSmooth k j
        compact_support := cutoffs.baseCompact k j
        support_subset := cutoffs.baseSupport k j }
    let Ko (k : Fin J.size) (j : Fin N₀) : AtlasChartCutoff A' (L₀ j).chart :=
      { (L₀ j).output with
        cutoff := κ k j
        smooth_cutoff := cutoffs.sphereSmooth k j
        compact_support := cutoffs.sphereCompact k j
        support_subset := cutoffs.sphereSupport k j }
    let Din (k : Fin J.size) (j : Fin N₀) := associatedSphereTensorChartCutoff S E A σ hσ
      (b k) (J.chart k) (J.chartCutoff E k)
        (fun _ hx ↦ hJ k (J.chartCutoff_support_subset E k hx)) (L₀ j).chart (L₀ j).input
    let Dout (k : Fin J.size) (j : Fin N₀) :=
      associatedSphereTensorChartCutoff S E A' σ' hσ'
      (b k) (J.chart k) (Co k j) (cutoffs.principalSupport k j) (L₀ j).chart (Ko k j)
    let α (_k : Fin J.size) (j : Fin N₀) :=
      zeroExtendedSymbol Set.univ (L₀ j).output.cutoff (L₀ j).symbol
    let β (k : Fin J.size) (j : Fin N₀) :
        SymbolFunction r (A.rank (L₀ j).input.frameIndex * a)
        (A'.rank (L₀ j).output.frameIndex * a) :=
      fun y η ↦ tensorIdentitySymbolMap (A.rank (L₀ j).input.frameIndex)
        (A'.rank (L₀ j).output.frameIndex) a (α k j y η)
    let p (k : Fin J.size) (j : Fin N₀) :=
      liftedRightProductSymbol (n := n) (β k j) (γ k j)
    (∀ k j x, x ∈ tsupport (J.chartCutoff E k).cutoff → γ k j x = 1) ∧
    (∀ k j y, y ∈ tsupport (L₀ j).output.cutoff → κ k j y = 1) ∧
    (∀ k j, tsupport (κ k j) ⊆ (L₀ j).chart.symm ⁻¹'
      (A.chart (L₀ j).input.frameIndex).baseSet) ∧
    HasVerticalGlobalFamilyRealization Li Lo
      (fun j ↦ a * A.rank (L₀ j).input.frameIndex)
      (fun j ↦ a * A'.rank (L₀ j).output.frameIndex)
      (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
      p (fun k j ε ↦ rightProductCutoffSymbol (β k j) (γ k j) ε)
      (fun k j ↦ EuclideanSpace.finAddEquivProd.symm ''
        (tsupport (J.chartCutoff E k).cutoff ×ˢ tsupport (L₀ j).output.cutoff))
      (fun k j ↦ associatedVerticalPieceFiberValue S E A σ A' σ' hσ hσ'
        (b k) (J.chart k) (J.chartCutoff E k) (L₀ j))
      V (fun k _ out ↦ ∀ z, πS z ∉ tsupport (J.cutoff k) → out.val z = 0)
      (fun k w out ↦ ∀ x : B, x ∈ (J.chart k).source →
        x ∈ (S.trivialization (b k)).baseSet → x ∈ (J.frame k).baseSet →
        ∀ y : OrthogonalSphere r,
          let q := (S.trivialization (b k)).toOpenPartialHomeomorph.symm (x, 1)
          out.val (associatedBundleMk G P (OrthogonalSphere r) q y) =
            (J.cutoff k x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
              ((tensorSectionOperator (E (projection q)) A.smoothSections
                A'.smoothSections (Q.toLinearMap - ∑ j, (L₀ j).toLinearMap)
                (associatedSphereTensorFiberRestriction (a := a)
                  S E A σ hσ q w)).val y))

/-- Global vertical regularization keeps the exact prescribed fiber operators and residual. -/
def HasAssociatedSphereTensorVerticalGlobalFamilyRegularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (Q : AtlasPseudodifferentialOperator A A' 1)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (N₀ : ℕ) (L₀ : Fin N₀ → AtlasPseudodifferentialPiece A A' 1)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet) : Prop :=
    letI := modelTopology V₀ E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI (x : B) : FiniteDimensional ℂ (E x) :=
      VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      ∃ cutoffs : AssociatedVerticalGlobalCutoffFamily S E A A' N₀ L₀ J b,
        HasAssociatedVerticalGlobalFamilyCutoffs S E A σ A' σ'
          hσ hσ' Q hQ N₀ L₀ J b hJ Li Lo cutoffs

omit [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z] [T2Space B] in
private theorem productChartExtendedFunction_eq_zero_of_notMem_base
    (b : B) (c : OpenPartialHomeomorph B X)
    (d : OpenPartialHomeomorph (OrthogonalSphere r) Y) :
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (Target : Z → Type*) [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
      [TopologicalSpace (TotalSpace Unit Target)] (A : SmoothComplexBundleAtlas (n := n + r) Target)
      (cutoff : AtlasChartCutoff A (associatedSphereProductChart S b c d))
      (v : 𝓢(XY, EuclideanSpace ℂ (Fin (A.rank cutoff.frameIndex)))) (K : Set X) (L : Set Y),
      tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm '' (K ×ˢ L) →
      ∀ z : Z, πS z ∉ c.symm '' K → cutoff.extendedFunction v z = 0 := by
  let := associatedSphereChartedSpace S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  intro Target _ _ _ A cutoff v K L hv z hz
  refine associatedSphereChart_extendedFunction_eq_zero_of_notMem_base S b c d
    Target A cutoff v K ?_ z hz
  intro x hx
  obtain ⟨p, hp, hpx⟩ := hv hx
  have hcoords : split x = p := by rw [← hpx, split.apply_symm_apply]
  rw [hcoords]
  exact hp.1

omit [T2Space B] in
/-- One parameter regularizes the specified vertical family and retains its exact residual. -/
theorem exists_associatedSphereTensorVerticalGlobalFamily_regularization
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (Q : AtlasPseudodifferentialOperator A A' 1)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (N₀ : ℕ) (L₀ : Fin N₀ → AtlasPseudodifferentialPiece A A' 1)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet) :
    HasAssociatedSphereTensorVerticalGlobalFamilyRegularization S E A σ A' σ'
      hσ hσ' Q hQ N₀ L₀ J b hJ := by
  delta HasAssociatedSphereTensorVerticalGlobalFamilyRegularization
  classical
  have hC (k : Fin J.size) :
      (J.chart k).symm '' tsupport (J.chartCutoff E k).cutoff ⊆
        (S.trivialization (b k)).baseSet :=
    fun _ hx ↦ hJ k (J.chartCutoff_support_subset E k hx)
  -- Apply local regularization to each base chart with the supplied sphere family.
  have hdata (k : Fin J.size) := exists_associatedSphereTensorVerticalFamily_regularization
    (a := a) S E A σ A' σ' hσ hσ' (b k) (J.chart k) (J.chart_mem_atlas k)
    (J.chartCutoff E k) (hC k) N₀ L₀
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let := associatedSphereChartedSpace S
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace ef.symm Z
  let := isManifold_linearModelChartedSpace ef.symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo
  -- Select the local cutoffs, maps and estimates for the supplied sphere pieces.
  delta HasAssociatedSphereTensorVerticalFamilyRegularization at hdata
  have hlocal (k : Fin J.size) := hdata k Li Lo
  choose γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ hγone hκone hκin hlocalData using hlocal
  let cutoffs : AssociatedVerticalGlobalCutoffFamily S E A A' N₀ L₀ J b :=
    ⟨γ, hγ, hcγ, hsγ, hbγ, κ, hκ, hcκ, hsκ⟩
  refine ⟨cutoffs, ?_⟩
  delta HasAssociatedVerticalGlobalFamilyCutoffs
  intro γCutoff κCutoff Co Ko Din Dout α β p
  refine ⟨hγone, hκone, hκin, ?_⟩
  apply HasVerticalGlobalFamilyRealization.of_local (A := AT) (B := AT') (Li := Li) (Lo := Lo)
  · exact hlocalData
  intro I O Tj hO hTj
  let N (_k : Fin J.size) := N₀
  let L (_k : Fin J.size) := L₀
  -- The full coordinate Schwartz support controls the original base support.
  have hTzero (k : Fin J.size) (j : Fin (N k)) (w : AT.smoothSections) (z : Z)
      (hz : πS z ∉ tsupport (J.cutoff k)) : (Tj k j w).val z = 0 := by
    let v := (hTj k j w).choose
    have hv := (hTj k j w).choose_spec
    have hz' : πS z ∉ (J.chart k).symm '' tsupport (J.chartCutoff E k).cutoff :=
      fun h ↦ hz (J.chartCutoff_support_subset E k h)
    have hsection := congrArg (fun u : AT'.smoothSections ↦ u.val z) hv.2.2.1
    have hzero := productChartExtendedFunction_eq_zero_of_notMem_base
      S (b k) (J.chart k) (L₀ j).chart T' AT' (Dout k j)
      v (tsupport (J.chartCutoff E k).cutoff) (tsupport (L₀ j).output.cutoff) hv.2.1 z hz'
    exact hsection.trans ((hO k j v z).trans hzero)
  have hTreturn (k : Fin J.size) (j : Fin (N k)) (w : AT.smoothSections)
      (x : B) (hx : x ∈ (J.chart k).source)
      (hxb : x ∈ (S.trivialization (b k)).baseSet) (hxe : x ∈ (J.frame k).baseSet)
      (y : OrthogonalSphere r) :
      let q := (S.trivialization (b k)).toOpenPartialHomeomorph.symm (x, 1)
      (Tj k j w).val (associatedBundleMk G P (OrthogonalSphere r) q y) =
        (J.cutoff k x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
          ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
            (L k j).toLinearMap (associatedSphereTensorFiberRestriction (a := a)
              S E A σ hσ q w)).val y) := by
    have hweight : (J.chartCutoff E k).cutoff (J.chart k x) = J.cutoff k x := by
      simpa only [ite_eq_left hx] using J.chartCutoff_pullback E k x
    have hreturn := (hTj k j w).choose_spec.2.2.2 x hx hxb hxe y
    have hweightComplex := congrArg Complex.ofReal hweight
    exact hreturn.trans (congrArg (fun c : ℂ ↦ c • _) hweightComplex)
  exact exists_associatedSphereTensorVertical_remainders (a := a)
    S E A σ A' σ' hσ hσ' Q hQ J b N L Tj hTzero hTreturn

end AtiyahSinger
