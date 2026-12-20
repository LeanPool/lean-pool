/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalRegularization
public import LeanPool.AtiyahSinger.Analysis.CompatibleChartGlobalSymbol
public import LeanPool.AtiyahSinger.Analysis.CompatibleChartPrincipalSymbol
import LeanPool.AtiyahSinger.Analysis.AtlasPseudodifferentialSumSymbol

/-!
# Principal class of the horizontal regularization for positive parameters

Public module ID: M0172.

The supplied regularized operators, fixed chart maps, and complete amplified
product-cutoff symbols use a positive regularization parameter. The two cutoff
weights and frame maps give intrinsic global-symbol representatives. Their
finite sum computes the principal class of the exact finite operator sum.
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

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

namespace PrincipalPseudodifferentialLocalization

/-- The full chart symbols represent the principal class of the horizontal sum. -/
def HasHorizontalCutoffPrincipalSymbol
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A) : Prop :=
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
    ∀ (Co : ∀ k : Fin L.size, BundleChartCutoff (r := a') E' (L.piece k).chart)
      (hCo : ∀ k, (L.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
        (S.trivialization (L.center k)).baseSet)
      (κ : Fin L.size → Fin J.size → Y → ℝ)
      (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
      (hκK : ∀ k j, HasCompactSupport (κ k j))
      (hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
        (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet),
      let Kout (k : Fin L.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
        ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
      let CP (k : Fin L.size) (j : Fin J.size) :=
        associatedSphereProductChart S (L.center k) (L.piece k).chart (J.chart j)
      let Din (k : Fin L.size) (j : Fin J.size) :=
        associatedSphereTensorChartCutoff S E A σ hσ (L.center k) (L.piece k).chart
          (L.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦
            L.piece_support k ⟨x, Or.inr hx, hxy⟩) (J.chart j) (J.chartCutoff j)
      let Dout (k : Fin L.size) (j : Fin J.size) :=
        associatedSphereTensorChartCutoff S E' A σ hσ (L.center k) (L.piece k).chart
          (Co k) (hCo k) (J.chart j) (Kout k j)
      let α (k : Fin L.size) :=
        zeroExtendedSymbol Set.univ (L.piece k).output.cutoff (L.piece k).symbol
      (∀ k, (Co k).frame = (L.piece k).output.frame) →
      (∀ k, tsupport (Co k).cutoff ⊆
        (L.piece k).chart.symm ⁻¹' (L.piece k).input.frame.baseSet) →
      ∀ (I : Fin L.size → ∀ j : Fin J.size, AT.smoothSections →ₗ[ℂ]
          𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))))
        (O : Fin L.size → ∀ j : Fin J.size,
          𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j))))
            →ₗ[ℂ] AT'.smoothSections),
        (∀ k j w z, I k j w z = (Din k j).localizedFunction w z) →
        (∀ k j v z, (O k j v).val z = (Dout k j).extendedFunction v z) →
        ∀ ε : ℝ, 0 < ε →
          let p (k : Fin L.size) (j : Fin J.size) :
              SymbolFunction (n + r) (a * A.rank (J.frameIndex j)) (a' * A.rank (J.frameIndex j)) :=
            fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))
              (productCutoffSymbol (α k) (κ k j) ε x ξ)
          ∀ (Q : Fin L.size → Fin J.size → AtlasPseudodifferentialOperator AT AT' 1)
            (U : Fin L.size → ∀ j : Fin J.size,
              𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))) →L[ℂ]
                𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j))))),
            (∀ k j, (Q k j).toLinearMap =
              (O k j).comp ((U k j).toLinearMap.comp (I k j))) →
            (∀ k j v z, U k j v z = quantize (p k j) v z) →
            ∃ g : Fin L.size → Fin J.size → atlasGlobalSymbolSpace AT AT' 1,
              (∀ k j z ξ, (g k j).val z ξ =
                compatibleChartGlobalSymbol AT AT' (CP k j) (Din k j) (Dout k j) (p k j) z ξ) ∧
              ∃ Pε : AtlasPseudodifferentialOperator AT AT' 1,
                Pε.toLinearMap = ∑ k, ∑ j, (Q k j).toLinearMap ∧
                Pε.principalSymbol =
                  atlasGlobalPrincipalSymbolClass AT AT' 1 (∑ k, ∑ j, g k j)

/-- The given regularized horizontal PDOs have the two-cutoff symbol class on their exact sum. -/
theorem exists_horizontalCutoff_principalSymbol
    (L : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
    (J : AtlasBundlePresentation A) :
    HasHorizontalCutoffPrincipalSymbol S E A σ E' L hσ J := by
  delta HasHorizontalCutoffPrincipalSymbol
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
  intro AT AT' Co hCo κ hκ hκK hκsupport Kout CP Din Dout α
  have hinput (k : Fin L.size) :
      (L.piece k).chart.symm '' tsupport (L.piece k).input.cutoff ⊆
        (S.trivialization (L.center k)).baseSet :=
    fun _ ⟨x, hx, hxy⟩ ↦ L.piece_support k ⟨x, Or.inr hx, hxy⟩
  intro hCoFrame hCoInput I O hI hO ε hε p Q U hQ hU
  have hCP (k : Fin L.size) (j : Fin J.size) :
      CP k j ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S (L.center k) (L.piece k).chart
      (L.piece k).chart_mem_atlas (J.chart j) (J.chart_mem_atlas j)
  -- The original two cross-support conditions are realized in opposite original frames.
  let Ci' (k : Fin L.size) : BundleChartCutoff (r := a') E' (L.piece k).chart :=
    { frame := (Co k).frame
      frame_mem_atlas := (Co k).frame_mem_atlas
      cutoff := (L.piece k).input.cutoff
      smooth_cutoff := (L.piece k).input.smooth_cutoff
      compact_support := (L.piece k).input.compact_support
      support_subset := by
        intro x hx
        refine ⟨((L.piece k).input.support_subset hx).1, ?_⟩
        rw [hCoFrame k]
        exact (L.piece k).input_support_in_output_frame hx }
  let Co' (k : Fin L.size) : BundleChartCutoff (r := a) E (L.piece k).chart :=
    { frame := (L.piece k).input.frame
      frame_mem_atlas := (L.piece k).input.frame_mem_atlas
      cutoff := (Co k).cutoff
      smooth_cutoff := (Co k).smooth_cutoff
      compact_support := (Co k).compact_support
      support_subset := fun x hx ↦ ⟨((Co k).support_subset hx).1, hCoInput k hx⟩ }
  have hio (k : Fin L.size) (j : Fin J.size) :
      tsupport (Din k j).cutoff ⊆ (CP k j).symm ⁻¹'
        (AT'.chart (Dout k j).frameIndex).baseSet := by
    let oppositeCutoff := associatedSphereTensorChartCutoff S E' A σ hσ (L.center k)
      (L.piece k).chart (Ci' k) (hinput k) (J.chart j) (J.chartCutoff j)
    exact fun z hz ↦ (oppositeCutoff.support_subset hz).2
  have hoi (k : Fin L.size) (j : Fin J.size) :
      tsupport (Dout k j).cutoff ⊆ (CP k j).symm ⁻¹'
        (AT.chart (Din k j).frameIndex).baseSet := by
    let oppositeCutoff := associatedSphereTensorChartCutoff S E A σ hσ (L.center k)
      (L.piece k).chart (Co' k) (hCo k) (J.chart j) (Kout k j)
    exact fun z hz ↦ (oppositeCutoff.support_subset hz).2
  have hα (k : Fin L.size) : IsSymbol Set.univ 1 (α k) :=
    isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1 (L.piece k).output.cutoff
      (L.piece k).output.smooth_cutoff (L.piece k).output.compact_support
      (Set.subset_univ _) (L.piece k).symbol (L.piece k).isSymbol
  have hp (k : Fin L.size) (j : Fin J.size) : IsSymbol Set.univ 1 (p k j) :=
    isSymbol_continuousLinearMap 1 _
      (isSymbol_productCutoffSymbol (α k) (hα k) (κ k j) (hκ k j) ε hε)
      ((tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j))).restrictScalars ℝ)
  have localSymbol (k : Fin L.size) (j : Fin J.size) :=
    exists_compatibleChartPrincipalSymbol AT AT' (CP k j) (hCP k j) (Din k j) (Dout k j)
      (hio k j) (hoi k j) (p k j) (hp k j) (I k j) (O k j) (hI k j) (hO k j)
      (Q k j) (U k j) (hQ k j) (hU k j)
  let g (k : Fin L.size) (j : Fin J.size) := (localSymbol k j).choose
  exact ⟨g, fun k j ↦ (localSymbol k j).choose_spec.1,
    AtlasPseudodifferentialOperator.exists_sum_sigma_principalSymbol AT AT' Q g
      (fun k j ↦ (localSymbol k j).choose_spec.2)⟩

end PrincipalPseudodifferentialLocalization

end AtiyahSinger
