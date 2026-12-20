/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalRegularizationData

import all LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalRegularizationData
import all LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus

/-!
# Regularization of the local horizontal lift

Public module ID: M0173.

Choose compact output plateaus in the base and sphere frames, followed by
localization and extension maps. These fixed maps give order-one
pseudodifferential operators for positive regularization parameters and a
controlled Sobolev approximation of the horizontal lift. The conclusion
retains all witnesses and the complete amplified product-cutoff symbols.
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


/-- Fixed cutoffs give order-one PDOs approximating the local horizontal lift as ε tends to zero. -/
theorem exists_associatedSphereTensorLocalHorizontal_regularization
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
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
    ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT'),
      HasAssociatedSphereTensorLocalHorizontalRegularization S E A σ E'
        L hσ b hinput houtput χ hχ hχsupport J Li Lo := by
  classical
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
  delta HasAssociatedSphereTensorLocalHorizontalRegularization
  have basePlateau := exists_horizontalBaseOutputPlateau S E E' L b houtput
  let Co := basePlateau.choose
  have hCo := basePlateau.choose_spec.1
  have hCoFrame := basePlateau.choose_spec.2.1
  have hCoInput := basePlateau.choose_spec.2.2.1
  have hCoOne := basePlateau.choose_spec.2.2.2
  -- Choose one sphere plateau for each weight of the specified original partition.
  have hplateau (j : Fin J.size) : ∃ κ : Y → ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
        tsupport κ ⊆ (J.chart j).target ∩
          (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet ∧
        ∀ y ∈ tsupport (J.chartCutoff j).cutoff, κ y = 1 := by
    obtain ⟨κ, hκ, hκK, hκsupport, hκone⟩ := exists_compact_cutoff_one_near
      (tsupport (J.chartCutoff j).cutoff)
      ((J.chart j).target ∩ (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
      (J.chartCutoff j).compact_support
      ((J.chart j).isOpen_inter_preimage_symm (A.chart (J.frameIndex j)).open_baseSet)
      (J.chartCutoff j).support_subset
    exact ⟨κ, hκ, hκK, hκsupport,
      fun y hy ↦ interior_subset (s := {y : Y | κ y = 1}) (hκone hy)⟩
  choose κ hκ hκK hκsupport hκone using hplateau
  let CP (j : Fin J.size) : OpenPartialHomeomorph Z XY :=
    associatedSphereProductChart S b L.chart (J.chart j)
  have hCP (j : Fin J.size) : CP j ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S b L.chart L.chart_mem_atlas
      (J.chart j) (J.chart_mem_atlas j)
  let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
    ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
  let Din (j : Fin J.size) : AtlasChartCutoff AT (CP j) :=
    associatedSphereTensorChartCutoff S E A σ hσ b L.chart L.input hinput
      (J.chart j) (J.chartCutoff j)
  let Dout (j : Fin J.size) : AtlasChartCutoff AT' (CP j) :=
    associatedSphereTensorChartCutoff S E' A σ hσ b L.chart Co hCo (J.chart j) (Kout j)
  refine ⟨Co, hCo, κ, hκ, hκK, hκsupport, hCoFrame, hCoInput, hCoOne, hκone, ?_⟩
  -- The two original finite-atlas norms select literal input and output maps before epsilon.
  let input (j : Fin J.size) := (Din j).exists_localize_sobolev_of_mem_maximalAtlas (hCP j) Li 1
  let output (j : Fin J.size) := (Dout j).exists_extend_sobolev_of_mem_maximalAtlas (hCP j) Lo 0
  let I (j : Fin J.size) := (input j).choose
  let O (j : Fin J.size) := (output j).choose
  have hI (j : Fin J.size) := (input j).choose_spec.1
  have hO (j : Fin J.size) := (output j).choose_spec.1
  have hlimit := exists_associatedSphereTensorLocalHorizontal_sobolev_approximation
    (a := a) S E A σ E' L hσ b hinput houtput χ hχ hχsupport hχone J
    Co hCoFrame hCo hCoOne κ hκ hκK hκsupport hκone I O hI hO Li Lo
  let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
  let cutoffSymbol (j : Fin J.size) (ε : ℝ) :
      SymbolFunction (n + r) (a * A.rank (J.frameIndex j)) (a' * A.rank (J.frameIndex j)) :=
    fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
      (productCutoffSymbol α (κ j) ε x ξ)
  let lift := associatedSphereTensorLocalHorizontalLift (a := a)
    S E A σ E' L hσ b χ hχ hχsupport houtput
  refine hasHorizontalPieceRealization_of_chartwise_operators Li Lo
    (fun j ↦ a * A.rank (J.frameIndex j)) (fun j ↦ a' * A.rank (J.frameIndex j))
    I O (fun j ↦ (Din j).localizedFunction) (fun j ↦ (Dout j).extendedFunction)
    hI hO lift cutoffSymbol hlimit ?_
  intro ε hε j
  -- The opposite-frame cutoff objects certify the exact cross-support requirements.
  let Ci' : BundleChartCutoff (r := a') E' L.chart :=
    { frame := Co.frame
      frame_mem_atlas := Co.frame_mem_atlas
      cutoff := L.input.cutoff
      smooth_cutoff := L.input.smooth_cutoff
      compact_support := L.input.compact_support
      support_subset := fun x hx ↦
        ⟨(L.input.support_subset hx).1, by
          change L.chart.symm x ∈ Co.frame.baseSet
          rw [hCoFrame]
          exact L.input_support_in_output_frame hx⟩ }
  let Co' : BundleChartCutoff (r := a) E L.chart :=
    { frame := L.input.frame
      frame_mem_atlas := L.input.frame_mem_atlas
      cutoff := Co.cutoff
      smooth_cutoff := Co.smooth_cutoff
      compact_support := Co.compact_support
      support_subset := fun x hx ↦ ⟨(Co.support_subset hx).1, hCoInput hx⟩ }
  have hi' : L.chart.symm '' tsupport Ci'.cutoff ⊆ (S.trivialization b).baseSet := hinput
  have ho' : L.chart.symm '' tsupport Co'.cutoff ⊆ (S.trivialization b).baseSet := hCo
  have hcrossIn :
      tsupport (Din j).cutoff ⊆ (CP j).symm ⁻¹' (AT'.chart (Dout j).frameIndex).baseSet := by
    let D' := associatedSphereTensorChartCutoff S E' A σ hσ b L.chart Ci' hi'
      (J.chart j) (J.chartCutoff j)
    exact fun z hz ↦ (D'.support_subset hz).2
  have hcrossOut :
      tsupport (Dout j).cutoff ⊆ (CP j).symm ⁻¹' (AT.chart (Din j).frameIndex).baseSet := by
    let D' := associatedSphereTensorChartCutoff S E A σ hσ b L.chart Co' ho'
      (J.chart j) (Kout j)
    exact fun z hz ↦ (D'.support_subset hz).2
  have hα : IsSymbol Set.univ 1 α := isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1
    L.output.cutoff L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _)
    L.symbol L.isSymbol
  have hαK : HasCompactSupport α :=
    hasCompactSupport_zeroExtendedSymbol Set.univ L.output.cutoff L.symbol L.output.compact_support
  let constructor := exists_associatedSphereTensorProductCutoffOperator
    (a := a) S E A σ E' hσ b L.chart L.chart_mem_atlas L.input Co hinput hCo
    (J.chart j) (J.chart_mem_atlas j) (J.chartCutoff j)
    (κ j) (hκ j) (hκK j) (hκsupport j) α hα hαK (κ j) (hκ j) (hκK j)
  let withCrossSupport := constructor hcrossIn hcrossOut
  let withCoordinates := withCrossSupport (I j) (O j) (hI j) (hO j)
  let data := withCoordinates ε hε
  let Q := data.choose
  let U := data.choose_spec.choose
  have hQ := data.choose_spec.choose_spec.1
  have hU := data.choose_spec.choose_spec.2.1
  exact ⟨Q, U, hQ, hU⟩

end AtiyahSinger
