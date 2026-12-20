/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalRemainderBound
public import LeanPool.AtiyahSinger.Analysis.CompactLocalSymbolCalculus
public import LeanPool.AtiyahSinger.Analysis.NativePresentationChartCutoff
import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalResidualL2Bound

/-!
# Global L² boundedness of the original whole vertical operator

Public module ID: M0154.

The actual equivariant sphere PDO supplies the existing smooth upstairs
vertical operator. Its specified zero-order sphere realization bounds that
same operator in the original native global metric models. The original base
partition only localizes the proof; its exact sum restores the whole map.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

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
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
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

/-- The equivariant vertical action is bounded between the specified native L² spaces. -/
def HasAssociatedSphereTensorVerticalGlobalL2Bound {m : ℝ}
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' m)
      (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hA hA')
      (Q₀ : L.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L'.toAtlasBundlePresentation.SobolevSpace 0),
      (∀ u : A.smoothSections, Q₀ (L.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L'.toAtlasBundlePresentation.smoothToSobolev 0 (Q.toLinearMap u)) →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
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
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      let V :=
        associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
        ∀ (_G₀ : AtlasBundlePresentation AT) (_G₀' : AtlasBundlePresentation AT')
          (l : ContinuousHermitianMetric T) (_hl : AT.IsSmoothHermitianMetric l)
          (l' : ContinuousHermitianMetric T') (_hl' : AT'.IsSmoothHermitianMetric l'),
          HasNativeAtlasL2Estimate AT AT' l l' (fun inclusion inclusion' ↦
            ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AT.smoothSections,
              ‖inclusion' (V w)‖ ≤ C * ‖inclusion w‖)

include k k' in
/-- The whole equivariant vertical PDO with its given zero-order realization is L² bounded. -/
theorem exists_associatedSphereTensorVertical_global_l2_bound
    {m : ℝ} (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedSphereTensorVerticalGlobalL2Bound (a := a) S E F F' σ σ' hσ hσ' (m := m) L L' := by
  delta HasAssociatedSphereTensorVerticalGlobalL2Bound
  classical
  -- The original finite compactly supported partition already makes the base compact.
  let : CompactSpace B := by
    refine ⟨?_⟩
    have hcompact : IsCompact (⋃ j : Fin J.size, tsupport (J.cutoff j)) :=
      isCompact_iUnion J.compact_support
    apply hcompact.of_isClosed_subset isClosed_univ
    intro x _
    by_contra hx
    have hzero (j : Fin J.size) : J.cutoff j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Set.mem_iUnion.mpr ⟨j, h⟩))
    have hsum := J.sum_cutoff x
    simp [hzero] at hsum
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Q₀ hQ₀
  have hlocal := exists_associatedSphereTensorFiberwise_global_l2_bound (a := a)
    S E F F' σ σ' hσ hσ' k k' ν L L' J b hJ (fun _ ↦ Q.toLinearMap)
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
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
  intro AT AT' V G₀ G₀' l hl l' hl'
  delta HasNativeAtlasL2Estimate
  intro N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair' sectionEquiv sectionEquiv' inclusion inclusion'
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let dm := linearModelDiffeomorph ef.symm Z
  have hπ : ContMDiff (𝓡 (n + r)) (𝓡 n) ∞ πS :=
    (smoothAssociatedSphereProjection S).contMDiff.comp dm.symm.contMDiff
  let M (j : Fin J.size) : AT'.smoothSections →ₗ[ℂ] AT'.smoothSections :=
    atlasSectionMul AT' (fun z ↦ (J.cutoff j (πS z) : ℂ))
      (Complex.ofRealCLM.contMDiff.comp ((J.smooth_cutoff j).comp hπ))
  let W (j : Fin J.size) : AT.smoothSections →ₗ[ℂ] AT'.smoothSections := (M j).comp V
  have hWvalue (j : Fin J.size) (w : AT.smoothSections) (z : Z) :
      (W j w).val z = (J.cutoff j (πS z) : ℂ) • (V w).val z := rfl
  have hWzero (j : Fin J.size) (w : AT.smoothSections) (z : Z)
      (hz : πS z ∉ tsupport (J.cutoff j)) : (W j w).val z = 0 := by
    have hzero : (J.cutoff j (πS z) : ℂ) = 0 :=
      (congrArg Complex.ofReal (image_eq_zero_of_notMem_tsupport hz)).trans Complex.ofReal_zero
    exact (hWvalue j w z).trans
      ((congrArg (fun c : ℂ ↦ c • (V w).val z) hzero).trans (zero_smul ℂ _))
  have hreturn (j : Fin J.size) (w : AT.smoothSections) (x : B)
      (_hx : x ∈ (J.chart j).source) (hxb : x ∈ (S.trivialization (b j)).baseSet)
      (_hxf : x ∈ (J.frame j).baseSet) (y : Y) :
      let q := (S.trivialization (b j)).toOpenPartialHomeomorph.symm (x, 1)
      (W j w).val (associatedBundleMk G P Y q y) =
        (J.cutoff j x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
          ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
            Q.toLinearMap
            (associatedSphereTensorFiberRestriction (a := a) S E A σ hA q w)).val y) := by
    let q := (S.trivialization (b j)).toOpenPartialHomeomorph.symm (x, 1)
    let z := associatedBundleMk G P Y q y
    have hprojection : πS z = x := (S.trivialization (b j)).proj_symm_apply' hxb
    have hwhole : (V w).val z = associatedSphereTensorFiberEquiv S E σ' q y
        ((tensorSectionOperator (E (projection q)) A.smoothSections A'.smoothSections
          Q.toLinearMap
          (associatedSphereTensorFiberRestriction (a := a) S E A σ hA q w)).val y) :=
      associatedSphereTensorVerticalOperator_apply (a := a) S E A σ hA A' σ' hA' Q hQ w q y
    change (W j w).val z = _
    have hweight : (J.cutoff j (πS z) : ℂ) = (J.cutoff j x : ℂ) :=
      congrArg (fun x ↦ (J.cutoff j x : ℂ)) hprojection
    exact (hWvalue j w z).trans
      ((congrArg (fun c : ℂ ↦ c • (V w).val z) hweight).trans
        (congrArg (fun v : T' z ↦ (J.cutoff j x : ℂ) • v) hwhole))
  have hsum (w : AT.smoothSections) : (∑ j, W j w) = V w := by
    apply Subtype.ext
    funext z
    have hweights (v : T' z) : (∑ j : Fin J.size, (J.cutoff j (πS z) : ℂ) • v) = v := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, J.sum_cutoff, Complex.ofReal_one]
      exact one_smul ℂ v
    simp only [Submodule.coe_sum, Finset.sum_apply, hWvalue, hweights]
  have hWbound := hlocal (fun _ ↦ Q₀) (fun _ ↦ hQ₀) W hWzero hreturn
    G₀ G₀' l hl l' hl'
  have hglobal := hWbound N N' kGlobal kGlobal' η e he hi e' he' hi' hpair hpair'
  let C := hglobal.choose
  have hC := hglobal.choose_spec.1
  have hbound := hglobal.choose_spec.2.2
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  intro w
  exact (congrArg (fun v ↦ ‖inclusion' v‖) (hsum w).symm).trans_le (hbound w)

end AtiyahSinger
