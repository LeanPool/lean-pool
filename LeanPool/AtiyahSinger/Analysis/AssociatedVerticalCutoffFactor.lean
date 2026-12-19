/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.NativePresentationChartCutoff
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePresentationSubordinate

/-!
# The coefficient factor of vertical regularization

Public module ID: M0217.

The finite factor uses the supplied base partition and sphere pieces. Each
term transports the complete sphere symbol through the associated frames and
retains the base weight, sphere input and output cutoffs, and frequency cutoff
at the split chart covector. The regularization parameter is unrestricted in
this definition.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] tensorTopology associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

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




/-- The actual vertical coefficient symbol for the specified scalar partition and pieces. -/
def verticalCutoffFactor
    (hA : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hA' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B) (Npiece : ℕ)
    (Lq : Fin Npiece → AtlasPseudodifferentialPiece A A' 1) (ε : ℝ) :
    letI := modelTopology V₀ E
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    (z : Z) → CotangentFiber (n := n + r) z → D z →ₗ[ℂ] D' z := by
  classical
  letI := modelTopology V₀ E
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro z ξ
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let AD := associatedSphereSmoothBundleAtlas S A σ hA
  let AD' := associatedSphereSmoothBundleAtlas S A' σ' hA'
  let CPv (k : Fin J.size) (j : Fin Npiece) :=
    associatedSphereProductChart S (b k) (J.chart k) (Lq j).chart
  exact
    ∑ k : Fin J.size, ∑ j : Fin Npiece,
      let y := (associatedSphereTrivialization S (b k) z).2
      let cov := split (covectorInChart (CPv k j) z ξ)
      if hz : z ∈ (CPv k j).source ∩
          (AD.chart (b k, (Lq j).input.frameIndex)).baseSet ∩
          (AD'.chart (b k, (Lq j).output.frameIndex)).baseSet then
        let eIn : D z ≃ₗ[ℂ]
            EuclideanSpace ℂ (Fin (A.rank (Lq j).input.frameIndex)) :=
          (AD.frameLinearEquiv (b k, (Lq j).input.frameIndex) z hz.1.2).trans
            (EuclideanSpace.equiv
              (Fin (A.rank (Lq j).input.frameIndex)) ℂ).symm.toLinearEquiv
        let eOut : D' z ≃ₗ[ℂ]
            EuclideanSpace ℂ (Fin (A'.rank (Lq j).output.frameIndex)) :=
          (AD'.frameLinearEquiv (b k, (Lq j).output.frameIndex) z hz.2).trans
            (EuclideanSpace.equiv
              (Fin (A'.rank (Lq j).output.frameIndex)) ℂ).symm.toLinearEquiv
        (((J.chartCutoff E k).cutoff (J.chart k (πS z)) *
          (Lq j).input.cutoff ((Lq j).chart y) *
          (Lq j).output.cutoff ((Lq j).chart y) *
          productFrequencyCutoff ε ‖cov.2‖ ‖cov.1‖ : ℝ) : ℂ) •
          (eOut.symm.toLinearMap.comp
            (((Lq j).symbol ((Lq j).chart y) cov.2).toLinearMap.comp eIn.toLinearMap)
              : D z →ₗ[ℂ] D' z)
      else (0 : D z →ₗ[ℂ] D' z)

/-- The full finite chart symbol is the identity amplification of its vertical factor. -/
theorem verticalCutoff_sum_eq_tensorFactor
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ k, tsupport (J.cutoff k) ⊆ (S.trivialization (b k)).baseSet)
    (N : ℕ)
    (pieces : Fin N → AtlasPseudodifferentialPiece A A' 1)
    (γ : Fin J.size → Fin N → X → ℝ)
    (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j)) (hcγ : ∀ k j, HasCompactSupport (γ k j))
    (hsγ : ∀ k j, tsupport (γ k j) ⊆ (J.chart k).target ∩
      (J.chart k).symm ⁻¹' (J.frame k).baseSet)
    (hbγ : ∀ k j, (J.chart k).symm '' tsupport (γ k j) ⊆ (S.trivialization (b k)).baseSet)
    (κ : Fin J.size → Fin N → Y → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hcκ : ∀ k j, HasCompactSupport (κ k j))
    (hsκ : ∀ k j, tsupport (κ k j) ⊆ (pieces j).chart.target ∩ (pieces j).chart.symm ⁻¹'
      (A'.chart (pieces j).output.frameIndex).baseSet)
    (hγone : ∀ k j x, x ∈ tsupport (J.chartCutoff E k).cutoff → γ k j x = 1)
    (hκone : ∀ k j y, y ∈ tsupport (pieces j).output.cutoff → κ k j y = 1)
    (ε : ℝ) :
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
    let Ko (k : Fin J.size) (j : Fin N) : AtlasChartCutoff A' (pieces j).chart :=
      { (pieces j).output with
        cutoff := κ k j
        smooth_cutoff := hκ k j
        compact_support := hcκ k j
        support_subset := hsκ k j }
    let CP (k : Fin J.size) (j : Fin N) :=
      associatedSphereProductChart S (b k) (J.chart k) (pieces j).chart
    let Din (k : Fin J.size) (j : Fin N) := associatedSphereTensorChartCutoff S E A σ hσ
      (b k) (J.chart k) (J.chartCutoff E k)
        (fun _ hx ↦ hJ k (J.chartCutoff_support_subset E k hx)) (pieces j).chart (pieces j).input
    let Dout (k : Fin J.size) (j : Fin N) :=
      associatedSphereTensorChartCutoff S E A' σ' hσ'
      (b k) (J.chart k) (Co k j) (hbγ k j) (pieces j).chart (Ko k j)
    let α (_k : Fin J.size) (j : Fin N) :=
      zeroExtendedSymbol Set.univ (pieces j).output.cutoff (pieces j).symbol
    let β (k : Fin J.size) (j : Fin N) :
        SymbolFunction r (A.rank (pieces j).input.frameIndex * a)
        (A'.rank (pieces j).output.frameIndex * a) :=
      fun y η ↦ tensorIdentitySymbolMap (A.rank (pieces j).input.frameIndex)
        (A'.rank (pieces j).output.frameIndex) a (α k j y η)
    ∀ (g : Fin J.size → Fin N → atlasGlobalSymbolSpace AT AT' 1),
      (∀ k j z ξ, (g k j).val z ξ =
        compatibleChartGlobalSymbol AT AT' (CP k j) (Din k j) (Dout k j)
          (rightProductCutoffSymbol (β k j) (γ k j) ε) z ξ) →
      ∀ (z : Z) (ξ : CotangentFiber (n := n + r) z),
        (∑ k, ∑ j, g k j).val z ξ =
          TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z)))
            (verticalCutoffFactor (a := a) S E A σ A' σ' hσ hσ' J b N pieces ε z ξ) := by
  classical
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
  intro AT AT' Co Ko CP Din Dout α β g hg z ξ
  let ev : atlasGlobalSymbolSpace AT AT' 1 →ₗ[ℂ] (T z →ₗ[ℂ] T' z) :=
    (LinearMap.proj ξ).comp ((LinearMap.proj z).comp
      (atlasGlobalSymbolSpace AT AT' 1).subtype)
  have heval := (map_sum ev (fun k : Fin J.size ↦ ∑ j : Fin N, g k j) Finset.univ).trans
    (Finset.sum_congr rfl (fun k _ ↦ map_sum ev (g k) Finset.univ))
  refine heval.trans ?_
  have factor (k : Fin J.size) := associatedSphereTensorVerticalSymbol_eq_finiteTensorFactor
    (a := a) S E A σ A' σ' hσ hσ' (b k) (J.chart k) (J.chartCutoff E k)
    (fun _ hx ↦ hJ k (J.chartCutoff_support_subset E k hx)) N pieces
    (γ k) (hγ k) (hcγ k) (hsγ k) (hbγ k) (hγone k)
    (κ k) (hκ k) (hcκ k) (hsκ k) (hκone k) ε
  have hj (k : Fin J.size) := factor k (fun j ↦ (g k j).val)
    (fun j y η ↦ (hg k j y η).trans
      (compatibleChartGlobalSymbol_eq_extendedCoordinateOperator _ _ _ _ _ _ y η)) z ξ
  change (∑ k : Fin J.size, ∑ j, (g k j).val z ξ) = _
  rw [Finset.sum_congr rfl (fun k _ ↦ hj k)]
  change (∑ k : Fin J.size, (LinearMap.lTensorHom (R := ℂ) (E (πS z))) _) =
    (LinearMap.lTensorHom (R := ℂ) (E (πS z))) _
  exact (map_sum (LinearMap.lTensorHom (R := ℂ) (E (πS z))) _ Finset.univ).symm

end AtiyahSinger
