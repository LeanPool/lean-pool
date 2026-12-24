/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelCoefficientNativeMetric
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorFourJointGreenConstruction
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedOperator
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedKernelGraphConstruction
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorOppositeJointL2Realization
public import LeanPool.AtiyahSinger.Analysis.EquivariantSectionSupport
public import LeanPool.AtiyahSinger.Analysis.GradedJointFormalAdjoint
public import LeanPool.AtiyahSinger.Analysis.GradedJointRange
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasKernelEquivalence
public import LeanPool.AtiyahSinger.Analysis.SmoothEquivariantIndex

/-!
# A graded square and its four Green kernels

Public module ID: M0156.

Four associated native models are chosen once for the closed graded
construction and shared with the opposite joint graphs. The full native
kernels of the sphere PDO and its metric adjoint provide two finite
representations and four integral Gram coefficient metrics. The four-joint
Green theorem gives kernel equivalences, closed ranges and finite kernels
using those same models, metrics and adjunctions.

The signed graded graph retains its exact domain and kernel formulas.
Its reverse closed graph is a formal adjoint; maximal adjoint-domain equality
is outside this statement.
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

private def HasNativeAtlasKernelRepresentation {r : ℕ}
    (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
    (ν : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
    (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∃ e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toAtlasPseudodifferentialOperator.toLinearMap.ker,
    (∀ v y, (e v).val.val y = (en v).val.val y) ∧
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation g v)).val.val (g • y) = σ.linearMap g y ((e v).val.val y)

private theorem nativeAtlasKernelRepresentation_of_kernel {r : ℕ}
    (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (ν : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
    (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
    (hen : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
        (en (ρ.representation g v)).val =
          σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ g (en v).val) :
    HasNativeAtlasKernelRepresentation F F' σ ν Q ρ en := by
  delta HasNativeAtlasKernelRepresentation
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  have hAtlas := Q.exists_nativeAtlasKernelEquiv F.Fiber F'.Fiber
  let enA := hAtlas.choose
  have henA := hAtlas.choose_spec
  let e := en.trans enA
  have hevalue (v : Fin ρ.dimension → ℂ) (y : OrthogonalSphere r) :
      (e v).val.val y = (en v).val.val y := henA (en v) y
  refine ⟨e, hevalue, ?_⟩
  intro g y v
  calc
    _ = (en (ρ.representation g v)).val.val (g • y) := hevalue _ _
    _ = (σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ g (en v).val).val (g • y) :=
      congrArg (fun u : smoothSections (n := r) (r := F.rank) F.Fiber ↦ u.val (g • y)) (hen g v)
    _ = σ.linearMap g y ((en v).val.val y) := σ.sectionLinearMap_smul g (en v).val.val y
    _ = _ := congrArg (σ.linearMap g y) (hevalue v y).symm


private theorem exists_nativeAtlasKernelRepresentation {r : ℕ}
    (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (ν : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ') :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∃ (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
      (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
      (∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
        (en (ρ.representation g v)).val =
          σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ g (en v).val) ∧
      HasNativeAtlasKernelRepresentation F F' σ ν Q ρ en := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  obtain ⟨ρ, _, en, _, hen, _⟩ :=
    Q.exists_smoothKernelCokernelRepresentations 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ' hQ hQell
  exact ⟨ρ, en, hen, nativeAtlasKernelRepresentation_of_kernel F F' σ hσ ν Q ρ en hen⟩

section

variable {n r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
  (ν : Measure (OrthogonalSphere r)) [IsSmoothPositiveMeasure (n := r) ν]
  (hν : ∀ g : Matrix.orthogonalGroup (Fin r) ℝ,
    Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν)

variable (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation

variable {d : ℝ}
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
    (he : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ),
        (e (ρ.representation g v)).val =
          σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ g (e v).val)

variable {a : ℕ} [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [IsManifold (𝓡 n) ∞ B] [MeasurableSpace B]
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (h : SmoothHermitianMetric (n := n) (r := a) E)

local notation "C" => fun x : B ↦ E x ⊗[ℂ] K x

include hk hν he in
private theorem exists_associatedKernelCoefficientMetricRecord :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    ∃ (l : ContinuousHermitianMetric C) (_native : NativeAtlasMetricModel AC l (a * ρ.dimension)),
      AC.IsSmoothHermitianMetric l ∧
      IsAssociatedKernelGramPairing S E ρ h.pairing
        (fun s t ↦ ∫ y, k.pairing y ((e s).val.val y) ((e t).val.val y) ∂ν) l := by
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  intro AC
  obtain ⟨l, N, kN, cIso, heC, hiC, hl, hr, hm, hgram⟩ :=
    Q.exists_associatedKernelCoefficientNativeMetric S F F' σ hσ k hk ν hν ρ e he E h
  exact ⟨l, ⟨N, hr, ⟨cIso, heC, hiC⟩, kN, hm⟩, hl, hgram⟩

end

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

private def HasAssociatedGradedKernelMetricRecords
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) : Prop :=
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
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AK₀ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρp)
  let AK₁ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρp)
  HasGradedCoefficientMetricModels AC AC' AK₀ AK₁
    (a * ρ.dimension) (a' * ρ.dimension) (a * ρp.dimension) (a' * ρp.dimension)
    (IsAssociatedKernelGramPairing S E ρ h.pairing
      (fun v w ↦ ∫ y, k'.pairing y (evaluateMinus v y) (evaluateMinus w y) ∂ν))
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing
      (fun v w ↦ ∫ y, k'.pairing y (evaluateMinus v y) (evaluateMinus w y) ∂ν))
    (IsAssociatedKernelGramPairing S E ρp h.pairing
      (fun v w ↦ ∫ y, k.pairing y (evaluatePlus v y) (evaluatePlus w y) ∂ν))
    (IsAssociatedKernelGramPairing S E' ρp h'.pairing
      (fun v w ↦ ∫ y, k.pairing y (evaluatePlus v y) (evaluatePlus w y) ∂ν))
    (fun _ _ _ _ _ _ _ _ ↦ True)

include hk hk' in
omit [BorelSpace B] [MeasurableSpace Z] [BorelSpace Z] [T2Space Z]
  [CompactSpace Z] [SecondCountableTopology Z] in
private theorem exists_associatedGradedKernelMetricRecords
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (ρ ρp : FiniteContinuousRepresentation G)
    (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Q.metricFormalAdjoint k k').toLinearMap.ker)
    (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
    (hen : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (v : Fin ρ.dimension → ℂ),
        (en (ρ.representation g v)).val = σ'.smoothSectionRepresentation IG hσ' g (en v).val)
    (henp : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (v : Fin ρp.dimension → ℂ),
        (enp (ρp.representation g v)).val = σ.smoothSectionRepresentation IG hσ g (enp v).val)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y)
    (hevalue : ∀ v y, evaluateMinus v y = (en v).val.val y)
    (hepvalue : ∀ v y, evaluatePlus v y = (enp v).val.val y) :
    HasAssociatedGradedKernelMetricRecords S E F F' k k' E' h h' ν ρ ρp
      evaluateMinus evaluatePlus := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let Qn := Q.metricFormalAdjoint k k'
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
  -- Choose each coefficient model once from the actual Gram kernel, retaining rank and pairing.
  have hmetricD₀ :=
    exists_associatedKernelCoefficientMetricRecord S F F' σ hσ k hk ν hν ρp Q enp henp E h
  obtain ⟨d₀, nativeD₀, hd₀, hgramD₀⟩ := hmetricD₀
  have hmetricD₁ :=
    exists_associatedKernelCoefficientMetricRecord S F F' σ hσ k hk ν hν ρp Q enp henp E' h'
  obtain ⟨d₁, nativeD₁, hd₁, hgramD₁⟩ := hmetricD₁
  have hmetricC₀ :=
    exists_associatedKernelCoefficientMetricRecord S F' F σ' hσ' k' hk' ν hν ρ Qn en hen E h
  obtain ⟨c₀, nativeC₀, hc₀, hgramC₀⟩ := hmetricC₀
  have hmetricC₁ :=
    exists_associatedKernelCoefficientMetricRecord S F' F σ' hσ' k' hk' ν hν ρ Qn en hen E' h'
  obtain ⟨c₁, nativeC₁, hc₁, hgramC₁⟩ := hmetricC₁
  simp only [← hepvalue] at hgramD₀ hgramD₁
  simp only [← hevalue] at hgramC₀ hgramC₁
  delta HasAssociatedGradedKernelMetricRecords
  exact ⟨d₀, d₁, c₀, c₁, nativeD₀, nativeD₁, nativeC₀, nativeC₁,
    hd₀, hd₁, hc₀, hc₁, hgramC₀, hgramC₁, hgramD₀, hgramD₁, trivial⟩

private def associatedGradedKernelCompletion
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    AssociatedGradedKernelAtlasComparisonType (a := a) (a' := a') (μ := μ)
      S E F F' σ σ' E' ν hν := by
  delta AssociatedGradedKernelAtlasComparisonType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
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
  intro η A₀₀ A₁₀ A₀₁ A₁₁ finish
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let H₀ := C₀.horizontalLift S E A σ E' hA
  let H₁ := C₀.horizontalLift S E A' σ' E' hA'
  let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
  let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' QA hQA
  let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA JA hJA
  let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA JA hJA
  exact HasNativeGradedKernelModelContinuation η A₀₀ A₁₀ A₀₁ A₁₁
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F) (σ := σ) (k := k) h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F) (σ := σ) (k := k) h')
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F') (σ := σ') (k := k') h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F') (σ := σ') (k := k') h')
    (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)
    H₀ H₁ V₀ V₁ V₀a V₁a finish


private def HasAssociatedGradedKernelCompletionInAtlas
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (finish : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E') :
    AssociatedGradedKernelGreenRealizationInAtlasType F F' σ σ' := by
  delta AssociatedGradedKernelGreenRealizationInAtlasType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
  exact associatedGradedKernelCompletion S E F F' σ σ' k k' E' C₀ h h' ν hν
    A A' hA hA' QA JA hQA hJA
    (associatedGradedKernelAtlasCallback (μ := μ) S E F F' σ σ' E' ν hν finish
      A A' hA hA' QA JA hQA hJA)

private def HasAssociatedGradedKernelCompletionFromComparison
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA)
      (ρ ρp : FiniteContinuousRepresentation G)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
      (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
      HasAssociatedFourJointGreenRealizationInAtlas S E E' F F' σ σ' ρ ρp
        μ ν hν C₀ h h' k k' A A' hA hA' QA hQA JA hJA ep e →
      HasAssociatedGradedKernelMetricRecords S E F F' k k' E' h h' ν ρ ρp
        (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val) →
      HasAssociatedGradedKernelCompletionInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        (fun _ _ _ _ ↦ HasAssociatedGradedKernelCoefficientRealizations
          S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
          (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val))
        A A' hA hA' QA JA hQA hJA

private theorem associatedGradedKernelCompletion_of_comparison_and_records
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    HasAssociatedGradedKernelCompletionFromComparison S E F F' σ σ' k k' E' C₀ h h' ν hν := by
  delta HasAssociatedGradedKernelCompletionFromComparison
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA ρ ρp e ep hfourAll hrecords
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
  dsimp only [HasAssociatedGradedKernelMetricRecords, id] at hrecords
  dsimp only [HasAssociatedFourJointGreenRealizationInAtlas, id] at hfourAll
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
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  dsimp only [HasAssociatedGradedKernelCompletionInAtlas, associatedGradedKernelCompletion,
    associatedGradedKernelAtlasCallback, HasAssociatedGradedKernelCoefficientRealizations,
    HasAssociatedGradedKernelCoefficientComparison, HasNativeAssociatedTensorPairing, id]
  have hgeneric := HasFourJointGreenMetricComparison.toGradedKernelCompletion
    (rank₀ := a * F.rank) (rank₁ := a' * F.rank) (rank₂ := a * F'.rank) (rank₃ := a' * F'.rank)
    hfourAll hrecords
  dsimp only [NativeGradedCoefficientKernelConclusion, id] at hgeneric
  exact hgeneric

include hk hk' in
private theorem associatedGradedKernelCompletion_of_representations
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
    ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA)
      (ρ ρp : FiniteContinuousRepresentation G)
      (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Q.metricFormalAdjoint k k').toLinearMap.ker)
      (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
      (∀ (g : G) (v : Fin ρ.dimension → ℂ),
        (en (ρ.representation g v)).val = σ'.smoothSectionRepresentation IG hσ' g (en v).val) →
      (∀ (g : G) (v : Fin ρp.dimension → ℂ),
        (enp (ρp.representation g v)).val = σ.smoothSectionRepresentation IG hσ g (enp v).val) →
      ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
        (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
        (∀ v y, (e v).val.val y = (en v).val.val y) →
        (∀ v y, (ep v).val.val y = (enp v).val.val y) →
        (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
          (e (ρ.representation g v)).val.val (g • y) = σ'.linearMap g y ((e v).val.val y)) →
        (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
          (ep (ρp.representation g v)).val.val (g • y) = σ.linearMap g y ((ep v).val.val y)) →
        HasAssociatedGradedKernelCompletionInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
          (fun _ _ _ _ ↦ HasAssociatedGradedKernelCoefficientRealizations
            S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
            (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val))
          A A' hA hA' QA JA hQA hJA := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA ρ ρp en enp hen henp e ep hevalue hepvalue he hep
  have hfourAll := C₀.exists_associated_fourJointGreenRealization
    S E E' F F' σ σ' hσ hσ' ρ ρp μ ν hν hC h h' k k' hk hk' Q hQell hQ
    L₀ L₁ Bpres Bpres' b b' hb hb' ep hep e he
  have hrecords := exists_associatedGradedKernelMetricRecords S E F F' σ σ' hσ hσ'
    k k' hk hk' E' h h' ν hν Q ρ ρp en enp hen henp
    (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val) hevalue hepvalue
  exact associatedGradedKernelCompletion_of_comparison_and_records S E F F' σ σ' k k' E'
    C₀ h h' ν hν A A' hA hA' QA JA hQA hJA ρ ρp e ep hfourAll hrecords

private theorem associatedGradedKernelCompletion_of_selected_representations
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) :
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
    ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA)
      (ρ ρp : FiniteContinuousRepresentation G)
      (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Q.metricFormalAdjoint k k').toLinearMap.ker)
      (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
      (∀ (g : G) (v : Fin ρ.dimension → ℂ),
        (en (ρ.representation g v)).val = σ'.smoothSectionRepresentation IG hσ' g (en v).val) →
      (∀ (g : G) (v : Fin ρp.dimension → ℂ),
        (enp (ρp.representation g v)).val = σ.smoothSectionRepresentation IG hσ g (enp v).val) →
      ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
        (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
        (∀ v y, (e v).val.val y = (en v).val.val y) →
        (∀ v y, (ep v).val.val y = (enp v).val.val y) →
        (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
          (e (ρ.representation g v)).val.val (g • y) = σ'.linearMap g y ((e v).val.val y)) →
        (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
          (ep (ρp.representation g v)).val.val (g • y) = σ.linearMap g y ((ep v).val.val y)) →
        HasAssociatedGradedKernelCompletionInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
          (fun _ _ _ _ ↦ HasAssociatedGradedKernelCoefficientRealizations
            S E F F' σ σ' k k' E' C₀ h h' ν ρ ρp
            (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val))
          A A' hA hA' QA JA hQA hJA →
        HasAssociatedGradedKernelCompletionInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
          (HasAssociatedGradedKernelCoefficientData S E F F' σ σ' k k' E' C₀ h h' ν Q hσ hσ')
          A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA ρ ρp en enp hen henp e ep hevalue hepvalue he hep hcomplete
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
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  simp only [HasAssociatedGradedKernelCompletionInAtlas, associatedGradedKernelCompletion,
    associatedGradedKernelAtlasCallback] at hcomplete ⊢
  refine HasNativeGradedKernelModelContinuation.map_conclusion _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ ?_ hcomplete
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ X₀ X₁ Y₀ Y₁
    R₀ R₁ R₁₀ R₀₁ L La h
  delta HasAssociatedGradedKernelCoefficientData
  exact ⟨ρ, ρp, en, enp, hen, henp, e, ep, hevalue, hepvalue, he, hep, h⟩

include hk hk' in
private theorem associatedGradedKernelCompletion_of_native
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
    ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelCompletionInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        (HasAssociatedGradedKernelCoefficientData S E F F' σ σ' k k' E' C₀ h h' ν Q hσ hσ')
        A A' hA hA' QA JA hQA hJA := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
  -- Transport the literal section values of the complete native kernel representations.
  let Qn := Q.metricFormalAdjoint k k'
  have hQnell : Qn.IsElliptic := (Q.isElliptic_metricFormalAdjoint_iff k k').mpr hQell
  have hQng : Qn.IsEquivariant IG σ' σ hσ' hσ :=
    Q.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQ
  obtain ⟨ρ, en, hen, e, hevalue, he⟩ :=
    exists_nativeAtlasKernelRepresentation F' F σ' σ hσ' hσ ν Qn hQnell hQng
  obtain ⟨ρp, enp, henp, ep, hepvalue, hep⟩ :=
    exists_nativeAtlasKernelRepresentation F F' σ σ' hσ hσ' ν Q hQell hQ
  have hcomplete := associatedGradedKernelCompletion_of_representations S E F F' σ σ' hσ hσ'
    k k' hk hk' E' C₀ hC h h' ν hν Q hQell hQ L₀ L₁ Bpres Bpres' b b' hb hb'
    hQA hJA ρ ρp en enp hen henp e ep hevalue hepvalue he hep
  exact associatedGradedKernelCompletion_of_selected_representations S E F F' σ σ' hσ hσ'
    k k' E' C₀ h h' ν hν Q hQA hJA ρ ρp en enp hen henp e ep hevalue hepvalue he hep hcomplete

include hk hk' in
private theorem associatedGradedKernelGreenRealization_of_graph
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
    ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedClosedGradedOperatorsOfAtlasEquivariance S E F F' σ σ' hσ hσ' k k' E'
        C₀ h h' ν hν Q hQA hJA →
      HasAssociatedGradedKernelGreenRealizationInAtlas (S := S) (E := E) (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') (E' := E')
        C₀ h h' ν hν Q hσ hσ' A A' hA hA' QA JA hQA hJA := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA hactual
  delta HasAssociatedGradedKernelGreenRealizationInAtlas
    HasAssociatedGradedKernelGraphRealizationInAtlas associatedGradedKernelAtlasComparison
    associatedGradedKernelAtlasCallback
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
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  simp only
  apply HasNativeGradedGraphComparison.toKernelComparison
  · delta HasAssociatedClosedGradedOperatorsOfAtlasEquivariance
      HasAssociatedClosedGradedOperatorsAtlas at hactual
    exact hactual
  · exact C₀.exists_closed_opposite_horizontalVertical_jointRealizations S E A σ hA A' σ' hA' E'
      QA JA hQA hJA ν hν
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer
  · exact associatedGradedKernelCompletion_of_native S E F F' σ σ' hσ hσ' k k' hk hk' E'
      C₀ hC h h' ν hν Q hQell hQ L₀ L₁ Bpres Bpres' b b' hb hb' hQA hJA

include hk hk' in
/-- One original graded square carries both full kernel representations and all four Green maps. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_gradedKernelGreenRealization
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
    ∃ (hQA : QA.IsEquivariant IG σ σ' hA hA')
      (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelGreenRealizationInAtlas (S := S) (E := E) (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') (E' := E')
        C₀ h h' ν hν Q hσ hσ' A A' hA hA' QA JA hQA hJA := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA
  -- Obtain all geometric and adjoint witnesses once from the original joint construction.
  have hactual := C₀.exists_associated_closed_gradedOperator
    S E F F' σ σ' hσ hσ' k k' hk hk' E' h h' ν hν Q hQ
  obtain ⟨hQA, hJA, hactual⟩ := hactual
  refine ⟨hQA, hJA, ?_⟩
  exact associatedGradedKernelGreenRealization_of_graph S E F F' σ σ' hσ hσ' k k' hk hk' E'
    C₀ hC h h' ν hν Q hQell hQ L₀ L₁ Bpres Bpres' b b' hb hb' hQA hJA hactual

end AtiyahSinger
