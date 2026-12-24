/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalVerticalCommutation
public import LeanPool.AtiyahSinger.Analysis.AtlasJointL2Realization
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductDensity

/-!
# The two actual associated joint graphs in four specified L² models

Public module ID: M0176.

Use the same four native models, bundle isomorphisms and metric pairings for
both simultaneous closures. The actual horizontal lift of the supplied principal
localization and the full vertical sphere operator determine the first joint
map; their supplied integral adjoints determine the second. Original horizontal-
vertical commutation gives the cross-pairing identity on smooth sections, then
continuity extends it to both joint closures. No separate-domain intersection,
replacement tensor-product Hilbert space, or new model choice occurs.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- Two specified closed graphs define densely defined operators with a common cross pairing. -/
def HasClosedJointGraphsWithCrossPairing {U₀ U₁ V₀ V₁ : Type*}
    [NormedAddCommGroup U₀] [NormedSpace ℂ U₀]
    [NormedAddCommGroup U₁] [NormedSpace ℂ U₁]
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    (graph₀ : Submodule ℂ (U₀ × (V₀ × V₁))) (graph₁ : Submodule ℂ (U₁ × (V₀ × V₁))) : Prop :=
  ∃ (R₀ : U₀ →ₗ.[ℂ] (V₀ × V₁)) (R₁ : U₁ →ₗ.[ℂ] (V₀ × V₁)),
    R₀.graph = graph₀ ∧ R₀.IsClosed ∧ Dense (R₀.domain : Set U₀) ∧
    R₁.graph = graph₁ ∧ R₁.IsClosed ∧ Dense (R₁.domain : Set U₁) ∧
    ∀ (u : R₀.domain) (v : R₁.domain),
      inner ℂ (R₀ u).1 (R₁ v).1 = inner ℂ (R₀ u).2 (R₁ v).2

/-- The metric pairing of two original atlas sections, as a function on the base. -/
def atlasSectionPairing {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (l : ContinuousHermitianMetric E) (u v : A.smoothSections) (z : M) : ℂ :=
  (l.toCore z).inner (u.val z) (v.val z)

/-- The integral atlas pairing with the zero section vanishes. -/
theorem integral_atlasSectionPairing_zero_right
    {m : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (l : ContinuousHermitianMetric E) (μ : Measure M) (u : A.smoothSections) :
    (∫ z, atlasSectionPairing A l u 0 z ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  let := l.toCore z
  exact InnerProductSpace.Core.inner_zero_right (u.val z)

/-- The two section operators are adjoint for the specified integral pairings. -/
def IsIntegralSectionAdjoint {Space Source Target : Type*} [MeasurableSpace Space]
    (μ : Measure Space) (sourcePairing : Source → Source → Space → ℂ)
    (targetPairing : Target → Target → Space → ℂ) (forward : Source → Target)
    (adjoint : Target → Source) : Prop :=
  ∀ u v, (∫ z, targetPairing (forward u) v z ∂μ) = ∫ z, sourcePairing u (adjoint v) z ∂μ

/-- Hermitian symmetry reverses the given integral adjunction. -/
theorem IsIntegralSectionAdjoint.reverse {Space Source Target : Type*}
    [MeasurableSpace Space] {μ : Measure Space} {sourcePairing : Source → Source → Space → ℂ}
    {targetPairing : Target → Target → Space → ℂ} {forward : Source → Target}
    {adjoint : Target → Source} (h : IsIntegralSectionAdjoint μ sourcePairing targetPairing
      forward adjoint)
    (hsource : ∀ u v z, conj (sourcePairing u v z) = sourcePairing v u z)
    (htarget : ∀ u v z, conj (targetPairing u v z) = targetPairing v u z) :
    IsIntegralSectionAdjoint μ targetPairing sourcePairing adjoint forward := by
  intro v u
  calc
    _ = conj (∫ z, sourcePairing u (adjoint v) z ∂μ) := by
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (hsource u (adjoint v) z).symm)
    _ = conj (∫ z, targetPairing (forward u) v z ∂μ) := congrArg conj (h u v).symm
    _ = _ := by
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ htarget (forward u) v z)

/-- Graph closure in a submodule gives membership in the closure of the original range. -/
theorem mem_graph_range_closure {A Z : Type*}
    [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (p : A →ₗ[ℂ] Z) {G : Submodule ℂ Z} (h : G = p.range.topologicalClosure)
    {x : Z} (hx : x ∈ G) : x ∈ closure (Set.range p) := by
  change x ∈ closure ((p.range : Submodule ℂ Z) : Set Z)
  rw [← Submodule.topologicalClosure_coe, ← h]
  exact hx

/-- An equality of the two continuous pairings extends to both original graph closures. -/
theorem inner_cross_eq_on_closures {A B X Y F₀ F₁ : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    (p : A → X × F₀ × F₁) (q : B → Y × F₀ × F₁)
    (h : ∀ a b, inner ℂ (p a).2.1 (q b).2.1 = inner ℂ (p a).2.2 (q b).2.2)
    {x : X × F₀ × F₁} {y : Y × F₀ × F₁}
    (hx : x ∈ closure (Set.range p)) (hy : y ∈ closure (Set.range q)) :
    inner ℂ x.2.1 y.2.1 = inner ℂ x.2.2 y.2.2 := by
  have hyclosed : IsClosed {y : Y × F₀ × F₁ |
      inner ℂ x.2.1 y.2.1 = inner ℂ x.2.2 y.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply hyclosed.closure_subset_iff.mpr ?_ hy
  rintro _ ⟨b, rfl⟩
  have hxclosed : IsClosed {x : X × F₀ × F₁ |
      inner ℂ x.2.1 (q b).2.1 = inner ℂ x.2.2 (q b).2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply hxclosed.closure_subset_iff.mpr ?_ hx
  rintro _ ⟨a, rfl⟩
  exact h a b

/-- Simultaneous graph closure and cross pairing in four prescribed native bundle models. -/
def HasNativeJointL2Realizations {d : ℕ} {Base : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Base]
    [T2Space Base] [CompactSpace Base] [SecondCountableTopology Base]
    [MeasurableSpace Base] [BorelSpace Base] (η : Measure Base)
    [IsSmoothPositiveMeasure (n := d) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : Base → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := d) E₀₀)
    (A₁₀ : SmoothComplexBundleAtlas (n := d) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := d) E₀₁)
    (A₁₁ : SmoothComplexBundleAtlas (n := d) E₁₁)
    (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections) : Prop :=
  ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    (N₀₀ N₁₀ N₀₁ N₁₁ : SmoothFiniteComplexBundle (n := d) Base)
    (k₀₀ : SmoothHermitianMetric (n := d) (r := N₀₀.rank) N₀₀.Fiber)
    (k₁₀ : SmoothHermitianMetric (n := d) (r := N₁₀.rank) N₁₀.Fiber)
    (k₀₁ : SmoothHermitianMetric (n := d) (r := N₀₁.rank) N₀₁.Fiber)
    (k₁₁ : SmoothHermitianMetric (n := d) (r := N₁₁.rank) N₁₁.Fiber),
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    ∀ (e₀₀ : Iso E₀₀ N₀₀.Fiber)
      (e₁₀ : Iso E₁₀ N₁₀.Fiber)
      (e₀₁ : Iso E₀₁ N₀₁.Fiber)
      (e₁₁ : Iso E₁₁ N₁₁.Fiber)
      (he₀₀ : IsSmoothAtlasBundleMap A₀₀
        (nativeSmoothComplexBundleAtlas N₀₀.Fiber) e₀₀.toHom.linearMap)
      (hi₀₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
        A₀₀ e₀₀.symm.toHom.linearMap)
      (he₁₀ : IsSmoothAtlasBundleMap A₁₀
        (nativeSmoothComplexBundleAtlas N₁₀.Fiber) e₁₀.toHom.linearMap)
      (hi₁₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
        A₁₀ e₁₀.symm.toHom.linearMap)
      (he₀₁ : IsSmoothAtlasBundleMap A₀₁
        (nativeSmoothComplexBundleAtlas N₀₁.Fiber) e₀₁.toHom.linearMap)
      (hi₀₁ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
        A₀₁ e₀₁.symm.toHom.linearMap)
      (he₁₁ : IsSmoothAtlasBundleMap A₁₁
        (nativeSmoothComplexBundleAtlas N₁₁.Fiber) e₁₁.toHom.linearMap)
      (hi₁₁ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁₁.Fiber)
        A₁₁ e₁₁.symm.toHom.linearMap),
      (∀ (z : Base) (v w : E₀₀ z),
        k₀₀.pairing z (e₀₀.linearEquiv z v) (e₀₀.linearEquiv z w) =
          (l₀₀.toCore z).inner v w) →
      (∀ (z : Base) (v w : E₁₀ z),
        k₁₀.pairing z (e₁₀.linearEquiv z v) (e₁₀.linearEquiv z w) =
          (l₁₀.toCore z).inner v w) →
      (∀ (z : Base) (v w : E₀₁ z),
        k₀₁.pairing z (e₀₁.linearEquiv z v) (e₀₁.linearEquiv z w) =
          (l₀₁.toCore z).inner v w) →
      (∀ (z : Base) (v w : E₁₁ z),
        k₁₁.pairing z (e₁₁.linearEquiv z v) (e₁₁.linearEquiv z w) =
          (l₁₁.toCore z).inner v w) →
      ∀ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
        (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
      let p₀₀ (u v : A₀₀.smoothSections) (z : Base) := (l₀₀.toCore z).inner (u.val z) (v.val z)
      let p₁₀ (u v : A₁₀.smoothSections) (z : Base) := (l₁₀.toCore z).inner (u.val z) (v.val z)
      let p₀₁ (u v : A₀₁.smoothSections) (z : Base) := (l₀₁.toCore z).inner (u.val z) (v.val z)
      let p₁₁ (u v : A₁₁.smoothSections) (z : Base) := (l₁₁.toCore z).inner (u.val z) (v.val z)
      IsIntegralSectionAdjoint η p₀₀ p₁₀ H₀ H₀a →
      IsIntegralSectionAdjoint η p₀₁ p₁₁ H₁ H₁a →
      IsIntegralSectionAdjoint η p₀₀ p₀₁ V₀ V₀a →
      IsIntegralSectionAdjoint η p₁₀ p₁₁ V₁ V₁a →
      let S₀₀ := (atlasSmoothSectionEquiv A₀₀ (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
        e₀₀ he₀₀ hi₀₀).trans (nativeSmoothSectionLinearEquiv N₀₀.Fiber)
      let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
      let S₁₀ := (atlasSmoothSectionEquiv A₁₀ (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
        e₁₀ he₁₀ hi₁₀).trans (nativeSmoothSectionLinearEquiv N₁₀.Fiber)
      let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
      let S₀₁ := (atlasSmoothSectionEquiv A₀₁ (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
        e₀₁ he₀₁ hi₀₁).trans (nativeSmoothSectionLinearEquiv N₀₁.Fiber)
      let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
      let S₁₁ := (atlasSmoothSectionEquiv A₁₁ (nativeSmoothComplexBundleAtlas N₁₁.Fiber)
        e₁₁ he₁₁ hi₁₁).trans (nativeSmoothSectionLinearEquiv N₁₁.Fiber)
      let i₁₁ := (k₁₁.smoothToL2 η).comp S₁₁.toLinearMap
      HasClosedJointGraphsWithCrossPairing
        (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.topologicalClosure
        (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.topologicalClosure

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
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℂ (F' y)] [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')
  (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z


local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

variable {a' : ℕ} [T2Space B]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- The two closed joint graphs and their cross pairing in the four specified models. -/
def AssociatedSphereHorizontalVerticalJointRealizationSpec
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (J : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν) : Prop :=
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
    letI := associatedSphereIsManifold S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
    letI : IsSmoothPositiveMeasure (n := n + r) η :=
      isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
    let A₀₀ := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let A₁₀ := associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let A₀₁ := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hσ'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hσ'
    let H₀ := C₀.horizontalLift S E A σ E' hσ
    let H₁ := C₀.horizontalLift S E A' σ' E' hσ'
    let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
    let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ
    let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hσ' A σ hσ J hJ
    let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hσ' A σ hσ J hJ
    HasNativeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a

/-- The original associated operators give two closed joint graphs with the same cross pairing. -/
theorem PrincipalPseudodifferentialLocalization.exists_closed_horizontalVertical_jointRealizations
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (J : AtlasPseudodifferentialOperator A' A d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (hJ : J.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ' σ hσ' hσ)
    (ν : Measure (OrthogonalSphere r)) [IsFiniteMeasure ν]
    [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : OrthogonalSphere r ↦ g • y) ν = ν) :
    AssociatedSphereHorizontalVerticalJointRealizationSpec S E A σ hσ A' σ' hσ' E'
      C₀ Q J hQ hJ ν hν := by
  unfold AssociatedSphereHorizontalVerticalJointRealizationSpec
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
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  intro A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a
  unfold HasNativeJointL2Realizations
  intro l₀₀ l₁₀ l₀₁ l₁₁
    N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  intro e₀₀ e₁₀ e₀₁ e₁₁ he₀₀ hi₀₀ he₁₀ hi₁₀ he₀₁ hi₀₁ he₁₁ hi₁₁
    hk₀₀ hk₁₀ hk₀₁ hk₁₁ H₀a H₁a _ _ _ _ hH₀ hH₁ hV₀ hV₁
  let S₀₀ := (atlasSmoothSectionEquiv A₀₀ (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
    e₀₀ he₀₀ hi₀₀).trans (nativeSmoothSectionLinearEquiv N₀₀.Fiber)
  let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
  let S₁₀ := (atlasSmoothSectionEquiv A₁₀ (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
    e₁₀ he₁₀ hi₁₀).trans (nativeSmoothSectionLinearEquiv N₁₀.Fiber)
  let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
  let S₀₁ := (atlasSmoothSectionEquiv A₀₁ (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
    e₀₁ he₀₁ hi₀₁).trans (nativeSmoothSectionLinearEquiv N₀₁.Fiber)
  let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
  let S₁₁ := (atlasSmoothSectionEquiv A₁₁ (nativeSmoothComplexBundleAtlas N₁₁.Fiber)
    e₁₁ he₁₁ hi₁₁).trans (nativeSmoothSectionLinearEquiv N₁₁.Fiber)
  let i₁₁ := (k₁₁.smoothToL2 η).comp S₁₁.toLinearMap
  -- Reverse the two actual adjunctions by Hermitian symmetry on the same integral forms.
  have hV₁rev := IsIntegralSectionAdjoint.reverse hV₁
    (fun u v z ↦ (l₁₀.toCore z).conj_inner_symm _ _)
    (fun u v z ↦ (l₁₁.toCore z).conj_inner_symm _ _)
  have hH₁rev := IsIntegralSectionAdjoint.reverse hH₁
    (fun u v z ↦ (l₀₁.toCore z).conj_inner_symm _ _)
    (fun u v z ↦ (l₁₁.toCore z).conj_inner_symm _ _)
  -- The two joint closures share precisely the already specified four native models and metrics.
  have hjoint₀ := A₀₀.exists_closed_jointL2Realization A₁₀ A₀₁
    l₀₀ l₁₀ l₀₁ N₀₀ N₁₀ N₀₁ k₀₀ k₁₀ k₀₁ η e₀₀ e₁₀ e₀₁
    he₀₀ hi₀₀ he₁₀ hi₁₀ he₀₁ hi₀₁ hk₀₀ hk₁₀ hk₀₁ H₀ V₀ H₀a V₀a hH₀ hV₀
  let R₀ := hjoint₀.choose
  have hR₀ := hjoint₀.choose_spec.1
  have hc₀ := hjoint₀.choose_spec.2.1
  have hd₀ := hjoint₀.choose_spec.2.2
  have hjoint₁ := A₁₁.exists_closed_jointL2Realization A₁₀ A₀₁
    l₁₁ l₁₀ l₀₁ N₁₁ N₁₀ N₀₁ k₁₁ k₁₀ k₀₁ η e₁₁ e₁₀ e₀₁
    he₁₁ hi₁₁ he₁₀ hi₁₀ he₀₁ hi₀₁ hk₁₁ hk₁₀ hk₀₁ V₁a H₁a V₁ H₁ hV₁rev hH₁rev
  let R₁ := hjoint₁.choose
  have hR₁ := hjoint₁.choose_spec.1
  have hc₁ := hjoint₁.choose_spec.2.1
  have hd₁ := hjoint₁.choose_spec.2.2
  have hinner₁₀ (u v : A₁₀.smoothSections) : inner ℂ (i₁₀ u) (i₁₀ v) =
      ∫ z, (l₁₀.toCore z).inner (u.val z) (v.val z) ∂η := by
    change inner ℂ (k₁₀.smoothToL2 η (S₁₀ u)) (k₁₀.smoothToL2 η (S₁₀ v)) = _
    rw [k₁₀.inner_smoothToL2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₁₀ z (u.val z) (v.val z)
  have hinner₀₁ (u v : A₀₁.smoothSections) : inner ℂ (i₀₁ u) (i₀₁ v) =
      ∫ z, (l₀₁.toCore z).inner (u.val z) (v.val z) ∂η := by
    change inner ℂ (k₀₁.smoothToL2 η (S₀₁ u)) (k₀₁.smoothToL2 η (S₀₁ v)) = _
    rw [k₀₁.inner_smoothToL2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ hk₀₁ z (u.val z) (v.val z)
  -- The original commutation identifies the two compositions before taking their inner products.
  have hcross (u : A₀₀.smoothSections) (v : A₁₁.smoothSections) :
      inner ℂ (i₁₀ (H₀ u)) (i₁₀ (V₁a v)) =
        inner ℂ (i₀₁ (V₀ u)) (i₀₁ (H₁a v)) := by
    have hcomm := DFunLike.congr_fun
      (C₀.horizontalLift_vertical_commute S E A σ hσ A' σ' hσ' E' Q hQ) u
    let pairing (w : A₁₁.smoothSections) := ∫ z, (l₁₁.toCore z).inner (w.val z) (v.val z) ∂η
    exact (hinner₁₀ (H₀ u) (V₁a v)).trans
      ((hV₁ (H₀ u) v).symm.trans ((congrArg pairing hcomm).trans
        ((hH₁ (V₀ u) v).trans (hinner₀₁ (V₀ u) (H₁a v)).symm)))
  let leftGraph := i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))
  let rightGraph := i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))
  have hgraphCross (x : k₀₀.L2SectionSpace η × k₁₀.L2SectionSpace η × k₀₁.L2SectionSpace η)
      (hx : x ∈ R₀.graph)
      (y : k₁₁.L2SectionSpace η × k₁₀.L2SectionSpace η × k₀₁.L2SectionSpace η)
      (hy : y ∈ R₁.graph) : inner ℂ x.2.1 y.2.1 = inner ℂ x.2.2 y.2.2 := by
    have hl : R₀.graph = leftGraph.range.topologicalClosure := hR₀
    have hr : R₁.graph = rightGraph.range.topologicalClosure := hR₁
    have hpairing (a : A₀₀.smoothSections) (b : A₁₁.smoothSections) :
        inner ℂ (leftGraph a).2.1 (rightGraph b).2.1 =
          inner ℂ (leftGraph a).2.2 (rightGraph b).2.2 := hcross a b
    clear_value leftGraph rightGraph
    exact inner_cross_eq_on_closures leftGraph rightGraph hpairing
      (mem_graph_range_closure leftGraph hl hx) (mem_graph_range_closure rightGraph hr hy)
  refine ⟨R₀, R₁, hR₀, hc₀, hd₀, hR₁, hc₁, hd₁, ?_⟩
  intro u v
  exact hgraphCross (u.val, R₀ u) (R₀.mem_graph u) (v.val, R₁ v) (R₁.mem_graph v)

end AtiyahSinger
