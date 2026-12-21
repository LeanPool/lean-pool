/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.FiniteRegularizationNormBounds

/-!
# Atlas vertical approximation for the associated sphere

The original vertical operator and its fixed supported residual admit a common
family of atlas approximations with positive- and negative-order estimates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff SchwartzMap

/-- A chart sum represents an exact prescribed global symbol. -/
def HasChartPrincipalFactor {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z) : Prop :=
  ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections),
    (∀ k j w z, I k j w z = localize k j w z) →
    (∀ k j v z, (O k j v).val z = extend k j v z) →
    ∀ ε : ℝ, 0 < ε → ∀ (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
      (U : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
      (∀ k j, (Q k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) →
      (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) →
      ∃ (P : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1),
        P.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap ∧
        P.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s ∧
        ∀ z ξ, s.val z ξ = formula ε z ξ

/-- Assemble the principal class and prescribed symbol from the same chart sum. -/
theorem HasChartPrincipalFactor.of_sum {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (chartFormula : ℝ → Outer → Inner → ∀ z : M,
      CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (principal : ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections),
      (∀ k j w z, I k j w z = localize k j w z) →
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      ∀ ε : ℝ, 0 < ε → ∀ (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
        (U : ∀ (_k : Outer) j,
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
            𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
        (∀ k j, (Q k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) →
        (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) →
        ∃ g : Outer → Inner → atlasGlobalSymbolSpace A B 1,
          (∀ k j z ξ, (g k j).val z ξ = chartFormula ε k j z ξ) ∧
          ∃ P : AtlasPseudodifferentialOperator A B 1,
            P.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap ∧
            P.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 (∑ k, ∑ j, g k j))
    (factor : ∀ ε (g : Outer → Inner → atlasGlobalSymbolSpace A B 1),
      (∀ k j z ξ, (g k j).val z ξ = chartFormula ε k j z ξ) →
      ∀ z ξ, (∑ k, ∑ j, g k j).val z ξ = formula ε z ξ) :
    HasChartPrincipalFactor (A := A) (B := B) rankIn rankOut localize extend symbol formula := by
  intro I O hI hO ε hε Q U hQ hU
  obtain ⟨g, hg, P, hP, hs⟩ := principal I O hI hO ε hε Q U hQ hU
  exact ⟨P, ∑ k, ∑ j, g k j, hP, hs, factor ε g hg⟩

end AtiyahSinger

section VerticalPrincipalFactor

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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

open scoped Classical in
/-- The complete vertical chart sum has the original tensor-factor symbol. -/
def HasAssociatedVerticalPrincipalFactor
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet)
    (N : ℕ)
    (L : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : ∀ _k : Fin J.size, Fin N → X → ℝ)
    (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j)) (hcγ : ∀ k j, HasCompactSupport (γ k j))
    (hsγ : ∀ k j, tsupport (γ k j) ⊆ (J.chart k).target ∩
      (J.chart k).symm ⁻¹' (J.frame k).baseSet)
    (hbγ : ∀ k j, (J.chart k).symm '' tsupport (γ k j) ⊆ (S.trivialization (b k)).baseSet)
    (κ : ∀ _k : Fin J.size, Fin N → Y → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hcκ : ∀ k j, HasCompactSupport (κ k j))
    (hsκ : ∀ k j, tsupport (κ k j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
      (A'.chart (L j).output.frameIndex).baseSet) : Prop :=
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
    let Co (k : Fin J.size) (j : Fin N) : BundleChartCutoff E (J.chart k) :=
      { J.chartCutoff E k with
        cutoff := γ k j
        smooth_cutoff := hγ k j
        compact_support := hcγ k j
        support_subset := hsγ k j }
    let Ko (k : Fin J.size) (j : Fin N) : AtlasChartCutoff A' (L j).chart :=
      { (L j).output with
        cutoff := κ k j
        smooth_cutoff := hκ k j
        compact_support := hcκ k j
        support_subset := hsκ k j }
    let Din (k : Fin J.size) (j : Fin N) := associatedSphereTensorChartCutoff S E A σ hσ
      (b k) (J.chart k) (J.chartCutoff E k)
        (fun _ hx ↦ hJ k (J.chartCutoff_support_subset E k hx)) (L j).chart (L j).input
    let Dout (k : Fin J.size) (j : Fin N) :=
      associatedSphereTensorChartCutoff S E A' σ' hσ'
      (b k) (J.chart k) (Co k j) (hbγ k j) (L j).chart (Ko k j)
    let α (_k : Fin J.size) (j : Fin N) :=
      zeroExtendedSymbol Set.univ (L j).output.cutoff (L j).symbol
    let β (k : Fin J.size) (j : Fin N) :
        SymbolFunction r (A.rank (L j).input.frameIndex * a)
        (A'.rank (L j).output.frameIndex * a) :=
      fun y η ↦ tensorIdentitySymbolMap (A.rank (L j).input.frameIndex)
        (A'.rank (L j).output.frameIndex) a (α k j y η)
    HasChartPrincipalFactor (A := AT) (B := AT')
      (fun j ↦ a * A.rank (L j).input.frameIndex)
      (fun j ↦ a * A'.rank (L j).output.frameIndex)
      (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
      (fun k j ε ↦ rightProductCutoffSymbol (β k j) (γ k j) ε)
      (fun ε z ξ ↦ TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z)))
        (verticalCutoffFactor (a := a) S E A σ A' σ' hσ hσ' J b N L ε z ξ))

private theorem HasAssociatedVerticalPrincipalFactor.of_data
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet)
    (N : ℕ)
    (L : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : ∀ _k : Fin J.size, Fin N → X → ℝ)
    (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j)) (hcγ : ∀ k j, HasCompactSupport (γ k j))
    (hsγ : ∀ k j, tsupport (γ k j) ⊆ (J.chart k).target ∩
      (J.chart k).symm ⁻¹' (J.frame k).baseSet)
    (hbγ : ∀ k j, (J.chart k).symm '' tsupport (γ k j) ⊆ (S.trivialization (b k)).baseSet)
    (κ : ∀ _k : Fin J.size, Fin N → Y → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hcκ : ∀ k j, HasCompactSupport (κ k j))
    (hsκ : ∀ k j, tsupport (κ k j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
      (A'.chart (L j).output.frameIndex).baseSet)
    (_hγone : ∀ k j x, x ∈ tsupport (J.chartCutoff E k).cutoff → γ k j x = 1)
    (_hκone : ∀ k j y, y ∈ tsupport (L j).output.cutoff → κ k j y = 1)
    (principal : HasAssociatedSphereTensorVerticalGlobalPrincipalSymbol
      S E A σ A' σ' hσ hσ' J b hJ (fun _ ↦ N) (fun _ ↦ L) γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ)
    (factors : ∀ ε : ℝ, type_of% (verticalCutoff_sum_eq_tensorFactor
      S E A σ A' σ' hσ hσ' J b hJ N L γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ _hγone _hκone ε)) :
    HasAssociatedVerticalPrincipalFactor S E A σ A' σ' hσ hσ'
      J b hJ N L γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ := by
  classical
  delta HasAssociatedSphereTensorVerticalGlobalPrincipalSymbol at principal
  delta HasAssociatedVerticalPrincipalFactor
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
  intro AT AT' Co Ko Din Dout α β
  apply HasChartPrincipalFactor.of_sum
    (chartFormula := fun ε k j ↦ compatibleChartGlobalSymbol AT AT'
      (associatedSphereProductChart S (b k) (J.chart k) (L j).chart) (Din k j) (Dout k j)
      (rightProductCutoffSymbol (β k j) (γ k j) ε))
  · exact principal
  · exact factors


/-- The original chart quantizations give the factored vertical symbol. -/
theorem exists_associatedVerticalPrincipalFactor
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet)
    (N : ℕ)
    (L : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : ∀ _k : Fin J.size, Fin N → X → ℝ)
    (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j)) (hcγ : ∀ k j, HasCompactSupport (γ k j))
    (hsγ : ∀ k j, tsupport (γ k j) ⊆ (J.chart k).target ∩
      (J.chart k).symm ⁻¹' (J.frame k).baseSet)
    (hbγ : ∀ k j, (J.chart k).symm '' tsupport (γ k j) ⊆ (S.trivialization (b k)).baseSet)
    (κ : ∀ _k : Fin J.size, Fin N → Y → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hcκ : ∀ k j, HasCompactSupport (κ k j))
    (hsκ : ∀ k j, tsupport (κ k j) ⊆ (L j).chart.target ∩ (L j).chart.symm ⁻¹'
      (A'.chart (L j).output.frameIndex).baseSet)
    (hκInput : ∀ k j, tsupport (κ k j) ⊆ (L j).chart.symm ⁻¹'
      (A.chart (L j).input.frameIndex).baseSet)
    (hγone : ∀ k j x, x ∈ tsupport (J.chartCutoff E k).cutoff → γ k j x = 1)
    (hκone : ∀ k j y, y ∈ tsupport (L j).output.cutoff → κ k j y = 1) :
    HasAssociatedVerticalPrincipalFactor S E A σ A' σ' hσ hσ'
      J b hJ N L γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ := by
  apply HasAssociatedVerticalPrincipalFactor.of_data S E A σ A' σ' hσ hσ'
    J b hJ N L γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ hγone hκone
  · exact exists_associatedSphereTensorVerticalGlobal_principalSymbol
      S E A σ A' σ' hσ hσ' J b hJ (fun _ ↦ N) (fun _ ↦ L) γ hγ hcγ hsγ hbγ
      κ hκ hcκ hsκ hκInput
  · exact verticalCutoff_sum_eq_tensorFactor S E A σ A' σ' hσ hσ' J b hJ N L
      γ hγ hcγ hsγ hbγ κ hκ hcκ hsκ hγone hκone

end AtiyahSinger

end VerticalPrincipalFactor

section AuxiliaryVerticalApproximation

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
  [T2Space B]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- Atlas approximation by the same principal symbols with the original residual bound. -/
def HasAtlasVerticalApproximation {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (residualSupport residualValue : Index → A.smoothSections → B.smoothSections → Prop) : Prop :=
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  ∃ (Cp Cn : ℝ) (Pat : Eps → AtlasPseudodifferentialOperator A B 1)
    (pAt : Eps → atlasGlobalSymbolSpace A B 1)
    (Wj : Index → A.smoothSections →ₗ[ℂ] B.smoothSections),
    0 ≤ Cp ∧ 0 ≤ Cn ∧ (∀ j u, residualSupport j u (Wj j u)) ∧
    (∀ j u, residualValue j u (Wj j u)) ∧
    (∀ ε, (Pat ε).principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 (pAt ε)) ∧
    (∀ ε z ξ, (pAt ε).val z ξ = formula ε.val z ξ) ∧
    (∀ ε u, ‖Lo.smoothToSobolev 0 ((Pat ε).toLinearMap u - V u + (∑ j, Wj j) u)‖ ≤
      Cp * ε.val * ‖Li.smoothToSobolev 1 u‖) ∧
    (∀ ε u, ‖Lo.smoothToSobolev (-1) ((Pat ε).toLinearMap u - V u + (∑ j, Wj j) u)‖ ≤
      Cn * ε.val * ‖Li.smoothToSobolev 0 u‖)

private theorem HasVerticalGlobalFamilyRealization.atlasApproximation
    {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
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
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (data : HasVerticalGlobalFamilyRealization Li Lo rankIn rankOut localize extend original
      symbol support value V residualSupport residualValue)
    (negative : ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections),
      (∀ k j w z, I k j w z = localize k j w z) →
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      HasGlobalDualQuantizationError Li Lo rankIn rankOut I O original symbol V)
    (principal : ∀ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
      (O : ∀ (_k : Outer) j,
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ] B.smoothSections),
      (∀ k j w z, I k j w z = localize k j w z) →
      (∀ k j v z, (O k j v).val z = extend k j v z) →
      ∀ ε : ℝ, 0 < ε → ∀ (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
        (U : ∀ (_k : Outer) j,
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
            𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
        (∀ k j, (Q k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) →
        (∀ k j v z, U k j v z = quantize (symbol k j ε) v z) →
        ∃ (P : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1),
          P.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap ∧
          P.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s ∧
          ∀ z ξ, s.val z ξ = formula ε z ξ) :
    HasAtlasVerticalApproximation Li Lo V formula residualSupport residualValue := by
  classical
  obtain ⟨I, O, hI, hO, Tj, Rb, hTj, hRb, W, hWV, hWs, hWr, Cp, hCp, hpositive⟩ := data
  obtain ⟨Cn, hCn, hnegative⟩ := negative I O hI hO Tj
    (fun k j w ↦ ⟨(hTj k j w).choose, (hTj k j w).choose_spec.1,
      (hTj k j w).choose_spec.2.2.1⟩) W hWV
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  have hone (t : Eps) :
      ∃ (P : AtlasPseudodifferentialOperator A B 1) (s : atlasGlobalSymbolSpace A B 1),
        P.principalSymbol = atlasGlobalPrincipalSymbolClass A B 1 s ∧
        (∀ z ξ, s.val z ξ = formula t.val z ξ) ∧
        (∀ u, ‖Lo.smoothToSobolev 0 (P.toLinearMap u - V u + (∑ k, W k) u)‖ ≤
          Cp * t.val * ‖Li.smoothToSobolev 1 u‖) ∧
        ∀ u, ‖Lo.smoothToSobolev (-1) (P.toLinearMap u - V u + (∑ k, W k) u)‖ ≤
          Cn * t.val * ‖Li.smoothToSobolev 0 u‖ := by
    obtain ⟨Q, U, Rε, hQ, hU, hRε, herr⟩ := hpositive t.val t.property.1 t.property.2
    obtain ⟨P, s, hP, hs, hfactor⟩ := principal I O hI hO t.val t.property.1 Q U hQ hU
    have hneg (v : A.smoothSections) :
        ‖Lo.smoothToSobolev (-1) (V v - ((∑ k, ∑ j, O k j (U k j (I k j v))) +
          (∑ k, W k) v))‖ ≤ Cn * t.val * ‖Li.smoothToSobolev 0 v‖ := by
      simpa only [LinearMap.sum_apply] using hnegative t.val t.property.1 t.property.2 U hU v
    have hb := finite_regularization_paired_norm_bounds
      (κ₀ := Outer) (κ₁ := Inner)
      (Li.smoothToSobolev 1) (Li.smoothToSobolev 0)
      (Lo.smoothToSobolev 0) (Lo.smoothToSobolev (-1)) V
      (∑ k, ∑ j, Tj k j) (∑ k, W k)
      (fun _ : Unit ↦ P.toLinearMap) (fun _ k j ↦ (Q k j).toLinearMap)
      (fun _ k j v ↦ O k j (U k j (I k j v))) Rb (fun _ ↦ Rε)
      Cp Cn (fun _ ↦ t.val) hWV
      (fun v ↦ by simpa only [LinearMap.sum_apply] using hRb v)
      (fun _ k j v ↦ congrArg (fun R : A.smoothSections →ₗ[ℂ] B.smoothSections ↦ R v) (hQ k j))
      (fun _ ↦ hP) (fun _ v ↦ hRε v) (fun _ ↦ herr) (fun _ v ↦ hneg v)
    exact ⟨P, s, hs, hfactor, fun u ↦ (hb () u).1, fun u ↦ (hb () u).2⟩
  choose Pat pAt hprincipal hformula hpos hneg using hone
  exact ⟨Cp, Cn, Pat, pAt, W, hCp, hCn, hWs, hWr, hprincipal, hformula, hpos, hneg⟩

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- The common vertical approximation property for the prescribed native chart data. -/
def HasAssociatedSphereVerticalAtlasApproximation
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (_hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Npiece : ℕ) (_Lq : Fin Npiece → AtlasPseudodifferentialPiece A A' 1),
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI : TopologicalSpace (TotalSpace Unit T) :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
      letI : TopologicalSpace (TotalSpace Unit T') :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI (x : B) : FiniteDimensional ℂ (E x) :=
        VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      ∀ (_Li : AtlasBundlePresentation AT) (_Lo : AtlasBundlePresentation AT'),
        let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
        Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Npiece Lq
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo V
  exact HasAtlasVerticalApproximation (m := n + r) (Index := Fin J.size)
    (Source := T) (Target := T') (A := AT) (B := AT') Li Lo V
    (fun ε z ξ ↦ TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z)))
      (verticalCutoffFactor (a := a) S E A σ A' σ' hA hA' J b Npiece Lq ε z ξ))
    (fun j _u out ↦ ∀ z,
      πS z ∉ tsupport (J.cutoff j) → out.val z = 0)
    (fun j u out ↦ ∀ x, x ∈ (J.chart j).source →
      x ∈ (S.trivialization (b j)).baseSet → x ∈ (J.frame j).baseSet →
      ∀ y : OrthogonalSphere r,
        let q := (S.trivialization (b j)).toOpenPartialHomeomorph.symm (x, 1)
        out.val (associatedBundleMk G P (OrthogonalSphere r) q y) =
          (J.cutoff j x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
            ((tensorSectionOperator (E (projection q)) A.smoothSections
              A'.smoothSections (Q.toLinearMap - ∑ j, (Lq j).toLinearMap)
              (associatedSphereTensorFiberRestriction (a := a)
                S E A σ hA q u)).val y))

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- The original approximation for every quantization and atlas Sobolev presentation. -/
def HasAssociatedVerticalAtlasApproximation
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Npiece : ℕ) (Lq : Fin Npiece → AtlasPseudodifferentialPiece A A' 1),
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI : TopologicalSpace (TotalSpace Unit T) :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
      letI : TopologicalSpace (TotalSpace Unit T') :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI (x : B) : FiniteDimensional ℂ (E x) :=
        VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
        let _V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
        HasAssociatedSphereVerticalAtlasApproximation S E F F' σ σ' hσ hσ' J b hJ
          Q hQ Npiece Lq Li Lo

omit [MeasurableSpace Z] [BorelSpace Z] in
private def HasAssociatedVerticalAtlasApproximationFromRegularization
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Npiece : ℕ) (Lq : Fin Npiece → AtlasPseudodifferentialPiece A A' 1),
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI : TopologicalSpace (TotalSpace Unit T) :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
      letI : TopologicalSpace (TotalSpace Unit T') :=
        tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI (x : B) : FiniteDimensional ℂ (E x) :=
        VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
        (cutoffs : AssociatedVerticalGlobalCutoffFamily S E A A' Npiece Lq J b),
        HasAssociatedVerticalGlobalFamilyCutoffs S E A σ A' σ' hA hA' Q hQ Npiece Lq J b hJ
          Li Lo cutoffs →
        HasAssociatedSphereVerticalAtlasApproximation S E F F' σ σ' hσ hσ' J b hJ
          Q hQ Npiece Lq Li Lo

omit [MeasurableSpace Z] [BorelSpace Z] [T2Space B] in
private theorem exists_associatedSphereTensorVertical_atlas_approximation_of_regularization
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedVerticalAtlasApproximationFromRegularization S E F F' σ σ' hσ hσ' J b hJ := by
  delta HasAssociatedVerticalAtlasApproximationFromRegularization
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Npiece Lq
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo cutoffs0 cutoffBounds0
  let γ0 := cutoffs0.baseCutoff
  have hγ0 := cutoffs0.baseSmooth
  have hcγ0 := cutoffs0.baseCompact
  have hsγ0 := cutoffs0.baseSupport
  have hbγ0 := cutoffs0.principalSupport
  let κ0 := cutoffs0.sphereCutoff
  have hκ0 := cutoffs0.sphereSmooth
  have hcκ0 := cutoffs0.sphereCompact
  have hsκ0 := cutoffs0.sphereSupport
  have hγone0 := cutoffBounds0.1
  have hκone0 := cutoffBounds0.2.1
  have hκin0 := cutoffBounds0.2.2.1
  have hIO0 := cutoffBounds0.2.2.2
  let Co0 (k : Fin J.size) (j : Fin Npiece) : BundleChartCutoff E (J.chart k) := {
    J.chartCutoff E k with
      cutoff := γ0 k j
      smooth_cutoff := hγ0 k j
      compact_support := hcγ0 k j
      support_subset := hsγ0 k j }
  have negativeData := associatedSphereTensorVerticalGlobal_error_sobolev_neg_one_bound
    (a := a) S E A σ A' σ' hA hA' Q hQ Npiece Lq J b hJ
    Co0 hbγ0 κ0 hκ0 hcκ0 hsκ0
  have principalData := exists_associatedVerticalPrincipalFactor
    (a := a) S E A σ A' σ' hA hA' J b hJ Npiece Lq
    γ0 hγ0 hcγ0 hsγ0 hbγ0 κ0 hκ0 hcκ0 hsκ0 hκin0 hγone0 hκone0
  delta HasAssociatedSphereVerticalAtlasApproximation
  apply HasVerticalGlobalFamilyRealization.atlasApproximation
    (m := n + r) (M := Z) (Outer := Fin J.size) (Inner := Fin Npiece)
    (Source := T) (Target := T') (A := AT) (B := AT')
  · exact hIO0
  · intro I O hI hO
    exact negativeData I O hI hO Li Lo
  · exact principalData

omit [MeasurableSpace Z] [BorelSpace Z] [T2Space B] in
/-- A fixed vertical family has atlas principal symbols and two uniform residual error bounds.
The residual retains its support and fiber formula for the native L² realization. -/
theorem exists_associatedSphereTensorVertical_atlas_approximation
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedVerticalAtlasApproximation S E F F' σ σ' hσ hσ' J b hJ := by
  delta HasAssociatedVerticalAtlasApproximation
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Npiece Lq
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology («E» := (πS : Z → B) *ᵖ E) («F» := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo V
  obtain ⟨cutoffs, certificate⟩ := exists_associatedSphereTensorVerticalGlobalFamily_regularization
    (a := a) S E A σ A' σ' hA hA' Q hQ Npiece Lq J b hJ Li Lo
  exact exists_associatedSphereTensorVertical_atlas_approximation_of_regularization
    S E F F' σ σ' hσ hσ' J b hJ Q hQ Npiece Lq Li Lo cutoffs certificate

end AtiyahSinger

end AuxiliaryVerticalApproximation
