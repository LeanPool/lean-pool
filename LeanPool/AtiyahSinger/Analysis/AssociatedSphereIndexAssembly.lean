/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedKernelGreenConstruction
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedKernelIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedCoefficientIndex
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricAdjointKernel
public import LeanPool.AtiyahSinger.Analysis.IndexIntertwining
public import LeanPool.AtiyahSinger.Analysis.SmoothEquivariantIndex
public import LeanPool.AtiyahSinger.Topology.AssociatedKZero

/-!
# The associated graded kernels and their coefficient index

Public module ID: M0118.

The proof obtains the graded Green certificate once and retains its graphs,
metrics, coefficient representations and kernel maps. Parametrices and the
fixed smooth conjugations identify the graded kernel-dimension difference with
the difference of the associated coefficient indices. The positive coefficient
representation comes from the kernel of Q; the negative one comes from the
kernel of its metric formal adjoint.

The same representation difference then gives the coefficient action on the
base symbol class. The regularized cutoff comparison is handled separately.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent

variable {n r a : ℕ} {P : Type u} {B : Type v} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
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
  (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
  (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

variable {a' : ℕ} [T2Space B] [SecondCountableTopology B]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

private theorem sphereIndex_eq_kernel_sub_metricAdjoint
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber ν 1)
    (hQell : Q.IsElliptic) (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (ρ ρp : FiniteContinuousRepresentation G)
    (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Q.metricFormalAdjoint k k').toLinearMap.ker)
    (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    (∀ (g : G) (v : Fin ρ.dimension → ℂ),
      (en (ρ.representation g v)).val = σ'.smoothSectionRepresentation IG hσ' g (en v).val) →
    (∀ (g : G) (v : Fin ρp.dimension → ℂ),
      (enp (ρp.representation g v)).val = σ.smoothSectionRepresentation IG hσ g (enp v).val) →
    Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
      finiteRepresentationClass ρp - finiteRepresentationClass ρ := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro hen henp
  obtain ⟨GQ, hGQ⟩ := Q.exists_parametrix_of_isElliptic hQell
  let cQ := Q.kerMetricFormalAdjointEquivCoker k k' L₀ L₁ GQ hGQ
  let enC := en.trans cQ
  let RE := σ.smoothSectionRepresentation IG hσ
  let RF := σ'.smoothSectionRepresentation IG hσ'
  have hrange (g : G) : Q.toLinearMap.range ≤ Q.toLinearMap.range.comap (RF g) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨RE g u, congrArg (fun f ↦ f u) (hQ g)⟩
  let RC := RF.quotient Q.toLinearMap.range hrange
  have hd (g : G) (v : Fin ρ.dimension → ℂ) :
      enC (ρ.representation g v) = RC g (enC v) := by
    change Q.toLinearMap.range.mkQ (en (ρ.representation g v)).val =
      Q.toLinearMap.range.mkQ (RF g (en v).val)
    rw [hen]
  apply Q.smoothEquivariantAnalyticIndex_eq IG σ σ' hσ hσ' hQ hQell ρp ρ enp enC henp
  intro g v
  let representative := Q.toLinearMap.range.mkQ v
  exact (hd g (enC.symm representative)).trans
    (congrArg (RC g) (enC.apply_symm_apply representative))

private def AssociatedGradedKernelIndexDifference
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ρ ρp : FiniteContinuousRepresentation G) (gradedIndex : ℤ) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  letI : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  letI : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  letI : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  let Pc := C₀.coefficientOperator S E E' ρ
  let Pcp := C₀.coefficientOperator S E E' ρp
  gradedIndex = Pcp.toLinearMap.index - Pc.toLinearMap.index

/-- The index of the original graded kernels and the two associated coefficient maps. -/
def HasAssociatedGradedKernelIndexFormula
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (ρ ρp : FiniteContinuousRepresentation G) (gradedIndex : ℤ) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  letI : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  letI : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  letI : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  let Pc := C₀.coefficientOperator S E E' ρ
  let Pcp := C₀.coefficientOperator S E E' ρp
  gradedIndex = Pcp.toLinearMap.index - Pc.toLinearMap.index ∧
  Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
    finiteRepresentationClass ρp - finiteRepresentationClass ρ ∧
  ∀ (g : SmoothCotangentMetric (n := n) (M := B))
    (p : AtlasSymbolFunction (n := n) E E'),
    let B₀ := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
    let B₁ := nativeSmoothComplexBundleAtlas (n := n) (r := a') E'
    ∀ (hs : IsSmoothOffZeroAtlasSymbol B₀ B₁ p)
      (hh : IsHomogeneousAtlasSymbol 1 p) (hi : IsEllipticAtlasSymbol p),
      C₀.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
        atlasGlobalPrincipalSymbolClass B₀ B₁ 1 (atlasRegularizedSymbol B₀ B₁ g 1 p hs hh) →
      analyticIndexOfComponents μ
        (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
          (associatedRepresentationKZero S.toIsPrincipalBundle
            (Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell))
          (atlasSymbolKClass B₀ B₁ p hs hi)) = gradedIndex

omit [MeasurableSpace Z] [BorelSpace Z] [T2Space Z] [CompactSpace Z]
  [SecondCountableTopology Z] [IsFiniteMeasure μ] in
private theorem associatedGradedKernelIndexFormula_of_index
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (ρ ρp : FiniteContinuousRepresentation G) (gradedIndex : ℤ) :
    AssociatedGradedKernelIndexDifference S E E' C₀ ρ ρp gradedIndex →
    Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
      finiteRepresentationClass ρp - finiteRepresentationClass ρ →
    HasAssociatedGradedKernelIndexFormula S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ
      ρ ρp gradedIndex := by
  intro hkernelIndex hQIndex
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  let : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  dsimp only [AssociatedGradedKernelIndexDifference] at hkernelIndex
  delta HasAssociatedGradedKernelIndexFormula
  simp only
  refine ⟨hkernelIndex, hQIndex, ?_⟩
  intro g p hs hh hi hbase
  have hp := C₀.coefficientOperator_analyticIndex S E E' ρp g p hs hh hi hbase
  have hn := C₀.coefficientOperator_analyticIndex S E E' ρ g p hs hh hi hbase
  rw [hQIndex, hkernelIndex]
  simp only [map_sub, AddMonoidHom.sub_apply, associatedRepresentationKZero_finiteClass,
    associatedKZeroClass]
  exact congrArg₂ (fun x y : ℤ ↦ x - y) hp hn

/-- The prescribed sphere kernel representations and literal atlas evaluation maps. -/
def HasAssociatedSphereKernelRepresentations
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG) :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    fun (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (QA : AtlasPseudodifferentialOperator A A' 1)
      (JA : AtlasPseudodifferentialOperator A' A 1)
      (finish : ∀ (ρ ρp : FiniteContinuousRepresentation G),
        ((Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y) →
        ((Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) → Prop) ↦
      ∃ ρ ρp : FiniteContinuousRepresentation G,
        ∃ (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
            (Q.metricFormalAdjoint k k').toLinearMap.ker)
          (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
          (∀ (g : G) (v : Fin ρ.dimension → ℂ),
            (en (ρ.representation g v)).val =
              σ'.smoothSectionRepresentation IG hSphere' g (en v).val) ∧
          (∀ (g : G) (v : Fin ρp.dimension → ℂ),
            (enp (ρp.representation g v)).val =
              σ.smoothSectionRepresentation IG hSphere g (enp v).val) ∧
          ∃ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
            (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
            (∀ v y, (e v).val.val y = (en v).val.val y) ∧
            (∀ v y, (ep v).val.val y = (enp v).val.val y) ∧
            (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
              (e (ρ.representation g v)).val.val (g • y) =
                σ'.linearMap g y ((e v).val.val y)) ∧
            (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
              (ep (ρp.representation g v)).val.val (g • y) =
                σ.linearMap g y ((ep v).val.val y)) ∧
            finish ρ ρp (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val)

private theorem associatedSphereKernelRepresentations_map
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (before after : ∀ (ρ ρp : FiniteContinuousRepresentation G),
        ((Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y) →
        ((Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) → Prop),
      (∀ (ρ ρp : FiniteContinuousRepresentation G)
        (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Q.metricFormalAdjoint k k').toLinearMap.ker)
        (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
        (∀ (g : G) (v : Fin ρ.dimension → ℂ),
          (en (ρ.representation g v)).val =
            σ'.smoothSectionRepresentation IG hSphere' g (en v).val) →
        (∀ (g : G) (v : Fin ρp.dimension → ℂ),
          (enp (ρp.representation g v)).val =
            σ.smoothSectionRepresentation IG hSphere g (enp v).val) →
        ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
          (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
          before ρ ρp (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val) →
          after ρ ρp (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val)) →
      HasAssociatedSphereKernelRepresentations F F' σ σ' k k' ν Q hSphere hSphere'
        A A' QA JA before →
      HasAssociatedSphereKernelRepresentations F F' σ σ' k k' ν Q hSphere hSphere'
        A A' QA JA after := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA before after transfer h
  delta HasAssociatedSphereKernelRepresentations at h ⊢
  obtain ⟨ρ, ρp, en, enp, hen, henp, e, ep, hevalue, hepvalue, he, hep, hcoeff⟩ := h
  exact ⟨ρ, ρp, en, enp, hen, henp, e, ep, hevalue, hepvalue, he, hep,
    transfer ρ ρp en enp hen henp e ep hcoeff⟩

/-- The full Green coefficient witnesses and their exact graded index formula. -/
def HasAssociatedGradedKernelCoefficientIndexData
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (hQell : Q.IsElliptic) (hQ : Q.IsEquivariant IG σ σ' hSphere hSphere') :
    AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientDataType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact HasAssociatedSphereKernelRepresentations F F' σ σ' k k' ν Q hSphere hSphere' A A' QA JA
    (fun ρ ρp evaluateMinus evaluatePlus ↦
      HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
        l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La ∧
      HasAssociatedGradedKernelIndexFormula S E F F' σ σ' hSphere hSphere' E'
        C₀ ν Q hQell hQ ρ ρp ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker))

/-- Transport the conclusion for each specified associated atlas and its four native models. -/
def AssociatedGradedKernelRealizationsTransfer
    (before after : AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a')
      S E F F' σ σ' E') : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  letI : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  letI : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  letI : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  ∀ (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η]
    (A₀₀ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T)
    (A₁₀ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U)
    (A₀₁ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T')
    (A₁₁ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U')
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections),
    NativeGradedKernelModelConclusionTransfer η A₀₀ A₁₀ A₀₁ A₁₁
      (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)
      (before η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a)
      (after η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a)

/-- Transport the conclusion for the two sphere operators and their associated atlas square. -/
def AssociatedGradedKernelCoefficientTransfer
    (before after : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a')
      S E F F' σ σ' E') :
    Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
    (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
    (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1),
    AssociatedGradedKernelRealizationsTransfer S E F F' σ σ' E'
      (before A A' QA JA) (after A A' QA JA)

private def associatedGradedKernelIndexDifferenceConclusion
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ρ ρp : FiniteContinuousRepresentation G) :
    AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact AssociatedGradedKernelIndexDifference S E E' C₀ ρ ρp
    ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker)

private def associatedGradedKernelIndexFormulaConclusion
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (ρ ρp : FiniteContinuousRepresentation G) :
    AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact HasAssociatedGradedKernelIndexFormula S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ
    ρ ρp ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker)

private def HasAssociatedGradedKernelIndexFormulaFromRealizations
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) : Prop :=
  (Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
    finiteRepresentationClass ρp - finiteRepresentationClass ρ) →
    AssociatedGradedKernelRealizationsTransfer S E F F' σ σ' E'
      (HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus)
      (associatedGradedKernelIndexFormulaConclusion S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ
        ρ ρp)

omit [IsFiniteMeasure μ] in
private theorem associatedGradedKernelIndexDifference_of_realizations
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y)
    (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) :
    AssociatedGradedKernelRealizationsTransfer S E F F' σ σ' E'
      (HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus)
      (associatedGradedKernelIndexDifferenceConclusion S E F F' σ σ' E' C₀ ρ ρp) := by
  delta AssociatedGradedKernelRealizationsTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusionTransfer
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusionTransfer
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoeff
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  let : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  dsimp only [HasAssociatedGradedKernelCoefficientRealizations,
    NativeGradedKernelModelConclusion.ofFourJointComparison,
    HasAssociatedGradedKernelCoefficientComparison, id] at hcoeff
  have hkernelIndex :=
    HasNativeGradedCoefficientGreenRealization.index_eq L La hLker hLaker hcoeff
  dsimp only [associatedGradedKernelIndexDifferenceConclusion,
    AssociatedGradedKernelIndexDifference, id]
  exact hkernelIndex

omit [IsFiniteMeasure μ] in
private theorem associatedGradedKernelIndexFormula_of_realizations
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) :
    HasAssociatedGradedKernelIndexFormulaFromRealizations S E F F' σ σ' hσ hσ'
      k k' E' C₀ h h' ν Q hQell hQ ρ ρp evaluateMinus evaluatePlus := by
  delta HasAssociatedGradedKernelIndexFormulaFromRealizations
  intro hQIndex
  delta AssociatedGradedKernelRealizationsTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusionTransfer
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusionTransfer
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoeff
  have hdiff := associatedGradedKernelIndexDifference_of_realizations S E F F' σ σ' k k' E'
    C₀ h h' ν ρ ρp evaluateMinus evaluatePlus
  have hkernelIndex := hdiff η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
    l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
    R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoeff
  dsimp only [associatedGradedKernelIndexFormulaConclusion, id]
  exact associatedGradedKernelIndexFormula_of_index S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ
    ρ ρp ((Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker) hkernelIndex hQIndex

private def HasAssociatedGradedKernelIndexDataFromGreen
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') : Prop :=
  AssociatedGradedKernelCoefficientTransfer S E F F' σ σ' E'
      (HasAssociatedGradedKernelCoefficientData S E F F' σ σ' k k' E' C₀ h h' ν Q hσ hσ')
      (HasAssociatedGradedKernelCoefficientIndexData S E F F' σ σ' k k' E' C₀ h h' ν Q
        hσ hσ' hQell hQ)

omit [IsFiniteMeasure μ] in
private theorem associatedGradedKernelIndexData_of_green
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber) :
    HasAssociatedGradedKernelIndexDataFromGreen S E F F' σ σ' hσ hσ' k k' E'
      C₀ h h' ν Q hQell hQ := by
  delta HasAssociatedGradedKernelIndexDataFromGreen
  delta AssociatedGradedKernelCoefficientTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA
  delta AssociatedGradedKernelRealizationsTransfer
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusionTransfer
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusionTransfer
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoeff
  dsimp only [HasAssociatedGradedKernelCoefficientIndexData, id]
  refine associatedSphereKernelRepresentations_map F F' σ σ' k k' ν Q hσ hσ' A A' QA JA
    (fun ρ ρp evaluateMinus evaluatePlus ↦
      HasAssociatedGradedKernelCoefficientRealizations S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
        evaluateMinus evaluatePlus η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
        l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La) _ ?_ ?_
  · intro ρ ρp en enp hen henp e ep hcoeff
    have hQIndex := sphereIndex_eq_kernel_sub_metricAdjoint F F' σ σ' hσ hσ' k k'
      ν Q hQell hQ L₀ L₁ ρ ρp en enp hen henp
    have hformula := associatedGradedKernelIndexFormula_of_realizations S E F F' σ σ' hσ hσ'
      k k' E' C₀ h h' ν Q hQell hQ ρ ρp (fun v ↦ (e v).val.val)
      (fun v ↦ (ep v).val.val) hQIndex
    have hIndex := hformula η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
      l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
      R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hcoeff
    exact ⟨hcoeff, hIndex⟩
  · exact hcoeff

/-- Preserve the actual associated graph witnesses while transporting their final conclusion. -/
theorem associatedGradedKernelGraph_of_transfer
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (before after : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a')
      S E F F' σ σ' E')
    (transfer : AssociatedGradedKernelCoefficientTransfer S E F F' σ σ' E' before after) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        before A A' hA hA' QA JA hQA hJA →
      HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        after A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA hactual
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  dsimp only [HasAssociatedGradedKernelGraphRealizationInAtlas,
    associatedGradedKernelAtlasComparison, associatedGradedKernelAtlasCallback, id] at hactual ⊢
  refine HasNativeGradedKernelComparison.map_conclusion _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ hactual
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer
  exact transfer A A' QA JA η _ _ _ _ _ _ _ _

include hk hk' in
/-- The same actual graded Green kernels compute the two associated coefficient indices. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_gradedKernelIndexRealization
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Bpres : SmoothBundlePresentation (n := n) (r := a) E)
    (Bpres' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Bpres.size → B) (b' : Fin Bpres'.size → B)
    (hb : ∀ j, tsupport (Bpres.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hb' : ∀ j, tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    let JA := (Q.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    ∃ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        (HasAssociatedGradedKernelCoefficientIndexData S E F F' σ σ' k k' E' C₀ h h' ν Q
          hσ hσ' hQell hQ) A A' hA hA' QA JA hQA hJA := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA
  obtain ⟨hQA, hJA, hactual⟩ := C₀.exists_associated_gradedKernelGreenRealization
    S E F F' σ σ' hσ hσ' k k' hk hk' E' hC h h' ν hν Q hQell hQ
    L₀ L₁ Bpres Bpres' b b' hb hb'
  refine ⟨hQA, hJA, ?_⟩
  have transfer := associatedGradedKernelIndexData_of_green S E F F' σ σ' hσ hσ' k k' E'
    C₀ h h' ν Q hQell hQ L₀ L₁
  exact associatedGradedKernelGraph_of_transfer S E F F' σ σ' k k' E' C₀ h h' ν hν
    _ _ transfer A A' hA hA' QA JA hQA hJA hactual

end AtiyahSinger
