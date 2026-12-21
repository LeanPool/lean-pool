/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalKernel
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalKernelRealization

/-!
# The actual horizontal operator on the full vertical kernel

Public module ID: M0169.

The full kernel representation of the same sphere PDO gives the source and
target coefficient equivalences. Their evaluation maps agree on every original
associated representative. Under these actual equivalences, the horizontal
operator is the already constructed coefficient PDO for the same localization.

Source: the finite kernel-coefficient argument in SG III.13.6. No index equality
or independent replacement of the source and target evaluation is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule
  associatedVectorTotalTopology tensorTopology continuousSMul_orthogonalSphere
  lieGroup_orthogonalGroup

/-- A common evaluation and its two kernel comparisons have the prescribed effect on sections. -/
def HasCoefficientKernelEvaluation {Evaluation Source Target : Type*}
    (evaluates : Evaluation → Prop) (sourceValues : Evaluation → Source → Prop)
    (targetValues : Evaluation → Target → Prop) (conclusion : Source → Target → Prop) : Prop :=
  ∃ ev, evaluates ev ∧
    ∃ source target, sourceValues ev source ∧ targetValues ev target ∧ conclusion source target

/-- Add a consequence of the original evaluation and its two section comparisons. -/
theorem HasCoefficientKernelEvaluation.map_conclusion {Evaluation Source Target : Type*}
    {evaluates : Evaluation → Prop} {sourceValues : Evaluation → Source → Prop}
    {targetValues : Evaluation → Target → Prop} {before after : Source → Target → Prop}
    (h : HasCoefficientKernelEvaluation evaluates sourceValues targetValues before)
    (transfer : ∀ ev source target, evaluates ev → sourceValues ev source →
      targetValues ev target → before source target → after source target) :
    HasCoefficientKernelEvaluation evaluates sourceValues targetValues after := by
  obtain ⟨ev, hev, source, target, hs, ht, hbefore⟩ := h
  exact ⟨ev, hev, source, target, hs, ht, transfer ev source target hev hs ht hbefore⟩

variable {n r a a' : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℂ (F' y)] [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')
  (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))
  {μ : MeasureTheory.Measure B} [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z


/-- The coefficient evaluation has the original fiber values in principal coordinates. -/
def IsAssociatedKernelEvaluation
    (original : (Fin ρ.dimension → ℂ) → ∀ y, F y)
    (ev : Hom ((πS : Z → B) *ᵖ K) D) : Prop :=
  ∀ (p : P) (y : OrthogonalSphere r) (v : Fin ρ.dimension → ℂ),
    ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
        (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
      associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl (original v y)

/-- The indicated section is obtained by the same coefficient evaluation on every fiber. -/
def IsAssociatedTensorEvaluationSection
    (ev : Hom ((πS : Z → B) *ᵖ K) D)
    (u : ∀ b, E b ⊗[ℂ] K b) (v : ∀ z, E (πS z) ⊗[ℂ] D z) : Prop :=
  ∀ z, v z = TensorProduct.map LinearMap.id (ev.linearMap z) (u (πS z))

/-- The same evaluation realizes both vertical kernels and their coefficient PDO. -/
def HasHorizontalLiftCoefficientKernelRealization
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
      (associatedOrthogonalRepresentationAtlas S ρ)
    let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
    let V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ
    HasCoefficientKernelEvaluation
      (IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val))
      (fun ev (Φ : AC.smoothSections ≃ₗ[ℂ] V.ker) ↦
        ∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val)
      (fun ev (Ψ : AC'.smoothSections ≃ₗ[ℂ] V'.ker) ↦
        ∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val)
      (fun Φ Ψ ↦ ∀ u, C₀.horizontalLift S E A σ E' hσ (Φ u).val =
        (Ψ ((C₀.coefficientOperator S E E' ρ).toLinearMap u)).val)

/-- The same coefficient PDO realizes the horizontal map between the two full vertical kernels. -/
theorem PrincipalPseudodifferentialLocalization.exists_horizontalLift_coefficientKernelRealization
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
    (he : ∀ (g : G) (y : OrthogonalSphere r) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation g v)).val.val (g • y) =
        σ.linearMap g y ((e v).val.val y)) :
    HasHorizontalLiftCoefficientKernelRealization S E E' A σ hσ A' σ' hσ' ρ C₀ Q hQ e := by
  delta HasHorizontalLiftCoefficientKernelRealization
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AC AC' V V'
  -- Obtain both actual full-kernel equivalences for this same Q and full representation.
  have hE := exists_associatedSphereTensorVerticalKernelRealization (a := a)
    S E A σ hσ A' σ' hσ' ρ Q hQ e he
  have hE' := exists_associatedSphereTensorVerticalKernelRealization (a := a')
    S E' A σ hσ A' σ' hσ' ρ Q hQ e he
  obtain ⟨ev, hev, Φ, hΦ⟩ := hE
  obtain ⟨ev', hev', Ψ, hΨ⟩ := hE'
  -- Equality on every original representative identifies the two evaluation witnesses.
  have hevEq : ev' = ev := by
    apply Hom.ext
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := (associatedVectorFiberMk_bijective S.toIsPrincipalBundle
        ρ.representation z.1 rfl).2 v
      exact (hev' z.1 z.2 w).trans (hev z.1 z.2 w).symm
  rw [hevEq] at hΨ
  refine ⟨ev, hev, Φ, Ψ, hΦ, hΨ, ?_⟩
  intro u
  -- The public horizontal comparison now uses precisely that common evaluation and PDO.
  apply Subtype.ext
  funext z
  let s : (Fin ρ.dimension → ℂ) →ₗ[ℂ] A.smoothSections :=
    Q.toLinearMap.ker.subtype.comp e.toLinearMap
  have h := C₀.horizontalLift_coefficientOperator S E A σ ρ E' s ev hev hσ
    (Φ u).val u (hΦ u) z
  exact h.trans (hΨ ((C₀.coefficientOperator S E E' ρ).toLinearMap u) z).symm

end AtiyahSinger
