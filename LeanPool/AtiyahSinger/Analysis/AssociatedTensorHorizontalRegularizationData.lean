/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorProductCutoffOperator

import all LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus

/-!
# Local horizontal regularization data

The chartwise Sobolev comparisons and chosen base output plateau give the fixed data.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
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

variable [T2Space B]

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)
local notation "V₁" => EuclideanSpace ℂ (Fin a')

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]


/-- The regularization uses the given localization, extension, and smooth horizontal lift. -/
def HasHorizontalPieceRealization {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Index → ℕ)
    (localize : ∀ j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, F z)
    (lift : A.smoothSections → B.smoothSections)
    (symbol : ∀ j, ℝ → SymbolFunction m (rankIn j) (rankOut j)) : Prop :=
  ∃ (I : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))
      →ₗ[ℂ] B.smoothSections),
    (∀ j w z, I j w z = localize j w z) ∧
    (∀ j v z, (O j v).val z = extend j v z) ∧
    ∃ R : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0,
      (∀ w, R (Li.smoothToSobolev 1 w) = Lo.smoothToSobolev 0 (lift w)) ∧
      HasFiniteChartPDORegularization Li Lo rankIn rankOut I O R symbol

/-- Chartwise operators and a Sobolev approximation give the finite-piece realization. -/
theorem hasHorizontalPieceRealization_of_chartwise_operators
    {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Index → ℕ)
    (I : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))
      →ₗ[ℂ] B.smoothSections)
    (localize : ∀ j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, F z)
    (hI : ∀ j w z, I j w z = localize j w z)
    (hO : ∀ j v z, (O j v).val z = extend j v z)
    (lift : A.smoothSections → B.smoothSections)
    (symbol : ∀ j, ℝ → SymbolFunction m (rankIn j) (rankOut j)) :
    letI := Li.sobolevNormedAddCommGroup 1
    letI := Li.sobolevNormedSpace 1
    letI := Lo.sobolevNormedAddCommGroup 0
    letI := Lo.sobolevNormedSpace 0
    let Operator (j : Index) :=
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))
    HasUniformSmoothOperatorApproximation (Li.smoothToSobolev 1) (Lo.smoothToSobolev 0) lift
      (fun ε (U : ∀ j, Operator j) ↦ ∀ j v z, U j v z = quantize (symbol j ε) v z)
      (fun U w ↦ ∑ j, O j (U j (I j w))) →
    (∀ ε, 0 < ε → ∀ j, ∃ (Q : AtlasPseudodifferentialOperator A B 1) (U : Operator j),
      Q.toLinearMap = (O j).comp (U.toLinearMap.comp (I j)) ∧
      ∀ v z, U v z = quantize (symbol j ε) v z) →
    HasHorizontalPieceRealization Li Lo rankIn rankOut localize extend lift symbol := by
  classical
  dsimp only
  intro ⟨R, hR, C, hC, hbound⟩ positive
  refine ⟨I, O, hI, hO, R, hR, C, hC, ?_⟩
  intro ε hε hε1
  choose Q U hQ hU using positive ε hε
  obtain ⟨Rε, hRε, herror⟩ := hbound ε hε hε1 U hU
  refine ⟨Q, U, Rε, hQ, hU, ?_, herror⟩
  intro w
  have hsum : (∑ j, O j (U j (I j w))) = ∑ j, (Q j).toLinearMap w := by
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg (fun f : A.smoothSections →ₗ[ℂ] B.smoothSections ↦ f w) (hQ j)).symm
  exact (hRε w).trans (congrArg (Lo.smoothToSobolev 0) hsum)

/-- The original horizontal lift admits a fixed-chart approximation in the given Sobolev norms. -/
def HasAssociatedSphereTensorLocalHorizontalRegularization
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (J : AtlasBundlePresentation A) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    AtlasBundlePresentation AT → AtlasBundlePresentation AT' → Prop := by
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  let := isManifold_linearModelChartedSpace e.symm Z
  intro AT AT' Li Lo
  exact
      ∃ (Co : BundleChartCutoff (r := a') E' L.chart)
        (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
        (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
        (hκK : ∀ j, HasCompactSupport (κ j))
        (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
          (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet),
        let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
          ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
        let Din (j : Fin J.size) := associatedSphereTensorChartCutoff S E A σ hσ b
          L.chart L.input hinput (J.chart j) (J.chartCutoff j)
        let Dout (j : Fin J.size) := associatedSphereTensorChartCutoff S E' A σ hσ b
          L.chart Co hCo (J.chart j) (Kout j)
        let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
        let cutoffSymbol (j : Fin J.size) (ε : ℝ) :
            SymbolFunction (n + r) (a * A.rank (J.frameIndex j))
              (a' * A.rank (J.frameIndex j)) :=
          fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
            (productCutoffSymbol α (κ j) ε x ξ)
        Co.frame = L.output.frame ∧
        (tsupport Co.cutoff ⊆ L.chart.symm ⁻¹' L.input.frame.baseSet) ∧
        (∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1) ∧
        (∀ j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ j y = 1) ∧
        HasHorizontalPieceRealization Li Lo
          (fun j ↦ a * A.rank (J.frameIndex j)) (fun j ↦ a' * A.rank (J.frameIndex j))
          (fun j w z ↦ (Din j).localizedFunction w z)
          (fun j v z ↦ (Dout j).extendedFunction v z)
          (associatedSphereTensorLocalHorizontalLift (a := a)
            S E A σ E' L hσ b χ hχ hχsupport houtput) cutoffSymbol

omit [IsManifold (𝓡 n) ∞ B] [ContinuousSMul Gᵐᵒᵖ P] [∀ x, NormedSpace ℂ (E x)]
  [VectorBundle ℂ V₀ E] [IsSmoothComplexBundle (n := n) (r := a) E]
  [T2Space B] [∀ x, NormedSpace ℂ (E' x)]
  [VectorBundle ℂ V₁ E'] [IsSmoothComplexBundle (n := n) (r := a') E']
  [T2Space Z] [SecondCountableTopology Z]
  [CompactSpace Z] in
/-- Choose a base cutoff equal to one near the original output support. -/
theorem exists_horizontalBaseOutputPlateau
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1) (b : B)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet) :
    ∃ Co : BundleChartCutoff (r := a') E' L.chart,
      L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet ∧
      Co.frame = L.output.frame ∧
      tsupport Co.cutoff ⊆ L.chart.symm ⁻¹' L.input.frame.baseSet ∧
      ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1 := by
  -- The base plateau stays inside the same principal chart and both original frames.
  let V := L.chart.target ∩ L.chart.symm ⁻¹'
    ((S.trivialization b).baseSet ∩ L.input.frame.baseSet ∩ L.output.frame.baseSet)
  have hV : IsOpen V := L.chart.isOpen_inter_preimage_symm
    (((S.trivialization b).open_baseSet.inter L.input.frame.open_baseSet).inter
      L.output.frame.open_baseSet)
  have hKV : tsupport L.output.cutoff ⊆ V := by
    intro x hx
    exact ⟨(L.output.support_subset hx).1,
      ⟨houtput ⟨x, hx, rfl⟩, L.output_support_in_input_frame hx⟩,
      (L.output.support_subset hx).2⟩
  have hbasePlateau : ∃ δ : X → ℝ,
      ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ V ∧
        tsupport L.output.cutoff ⊆ interior {x | δ x = 1} :=
    exists_compact_cutoff_one_near
      (tsupport L.output.cutoff) V L.output.compact_support hV hKV
  let δ : X → ℝ := hbasePlateau.choose
  have hδ : ContDiff ℝ ∞ δ := hbasePlateau.choose_spec.1
  have hδK : HasCompactSupport δ := hbasePlateau.choose_spec.2.1
  have hδV : tsupport δ ⊆ V := hbasePlateau.choose_spec.2.2.1
  have hδone : tsupport L.output.cutoff ⊆ interior {x | δ x = 1} :=
    hbasePlateau.choose_spec.2.2.2
  let Co : BundleChartCutoff (r := a') E' L.chart :=
    { frame := L.output.frame
      frame_mem_atlas := L.output.frame_mem_atlas
      cutoff := δ
      smooth_cutoff := hδ
      compact_support := hδK
      support_subset := fun x hx ↦ ⟨(hδV hx).1, (hδV hx).2.2⟩ }
  have hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hδV hx).2.1.1
  have hCoOne (x : X) (hx : x ∈ tsupport L.output.cutoff) : Co.cutoff x = 1 :=
    interior_subset (s := {x : X | δ x = 1}) (hδone hx)
  exact ⟨Co, hCo, rfl, fun x hx ↦ (hδV hx).2.1.2, hCoOne⟩

end AtiyahSinger
