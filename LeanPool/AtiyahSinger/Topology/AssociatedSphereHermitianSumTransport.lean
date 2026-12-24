/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedHermitianTwistedProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedSphereTwistedProduct

/-!
# Original Hermitian products in specified bundles

Public module ID: M1545.

The original equivariant support packet and factor maps are retained. Its
associated product is pulled by the actual inverse cotangent realization and
conjugated by the two supplied bundle isomorphisms. Both its original class
and its complete reciprocal boundary are retained together.

For native sums the caller supplies the literal original ofBoundary packet
and the composites of its selected tensor comparisons with its selected sum
isomorphisms. The construction uses the supplied native bundles and bundle isomorphisms.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Elementwise

/- The private lemma combines proper pullback and bundle congruence, preserving
  the class and transporting the boundary formula into the supplied bundles. -/
attribute [local instance] isFiniteRank_pullback

private theorem transport_exists_boundary {U V : Type*}
    [TopologicalSpace U] [LocallyCompactSpace U] [T2Space U]
    [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    {EF FF : U → Type*} [∀ x, AddCommGroup (EF x)] [∀ x, Module ℂ (EF x)]
    [TopologicalSpace (TotalSpace Unit EF)] [IsFiniteRank EF]
    [∀ x, AddCommGroup (FF x)] [∀ x, Module ℂ (FF x)]
    [TopologicalSpace (TotalSpace Unit FF)] [IsFiniteRank FF]
    {formula : ∀ x, EF x →ₗ[ℂ] FF x} {c : CompactSupportKZero U}
    {pred : CompactSupportTriple EF FF → Prop}
    (h : ∃ d : CompactSupportTriple EF FF, pred d ∧
      (∀ z : (d.controlᶜ : Set U),
        (d.boundary.linearEquiv z).toLinearMap = formula z.val) ∧
      d.compactSupportClass = c)
    (pull : C(V, U)) (hf : IsProperMap pull)
    (NS NT : V → Type*) [∀ z, AddCommGroup (NS z)] [∀ z, Module ℂ (NS z)]
    [TopologicalSpace (TotalSpace Unit NS)] [IsFiniteRank NS]
    [∀ z, AddCommGroup (NT z)] [∀ z, Module ℂ (NT z)]
    [TopologicalSpace (TotalSpace Unit NT)] [IsFiniteRank NT]
    (s : Iso (pull *ᵖ EF) NS) (t : Iso (pull *ᵖ FF) NT) :
    ∃ d : CompactSupportTriple NS NT,
      d.compactSupportClass = compactSupportKZeroPullback pull hf c ∧
      ∀ (z : (d.controlᶜ : Set V)) (w : EF (pull z.val)),
        d.boundary.linearEquiv z (s.linearEquiv z.val w) =
          t.linearEquiv z.val (formula (pull z.val) w) := by
  obtain ⟨a, _, ha, hc⟩ := h
  let pulled := a.pullback pull hf
  let d := pulled.congr s t
  refine ⟨d, ?_, ?_⟩
  · -- Proper pullback and the supplied bundle coordinates give the same K class.
    exact (pulled.compactSupportClass_congr s t).trans
      ((a.compactSupportClass_pullback pull hf).trans
        (congrArg (compactSupportKZeroPullback pull hf) hc))
  · -- Evaluate the original boundary at the same exterior point and cancel only s inverse.
    intro z w
    have hcongr := pulled.congr_apply s t z (s.linearEquiv z.val w)
    have hs : s.symm.linearEquiv z.val (s.linearEquiv z.val w) = w :=
      (s.linearEquiv z.val).symm_apply_apply w
    have hsource := congrArg (pulled.boundary.linearEquiv z) hs
    have hpull := RelativeTriple.pullback_apply a.boundary pull z w
    have hmatrix := LinearMap.congr_fun (ha ⟨pull z.val, z.property⟩) w
    exact hcongr.trans (congrArg (t.linearEquiv z.val)
      (hsource.trans (hpull.trans hmatrix)))

/-- The prescribed exterior boundary after pullback and transport into specified bundles. -/
def HasTransportedCompactSupportBoundary {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    (pull : C(V, U)) (EF FF : U → Type*)
    [∀ x, AddCommGroup (EF x)] [∀ x, Module ℂ (EF x)]
    [TopologicalSpace (TotalSpace Unit EF)]
    [∀ x, AddCommGroup (FF x)] [∀ x, Module ℂ (FF x)]
    [TopologicalSpace (TotalSpace Unit FF)]
    (formula : ∀ x, EF x →ₗ[ℂ] FF x) (targetClass : CompactSupportKZero V) : Prop :=
  ∀ (NS NT : V → Type*)
    [∀ z, AddCommGroup (NS z)] [∀ z, Module ℂ (NS z)]
    [TopologicalSpace (TotalSpace Unit NS)] [IsFiniteRank NS]
    [∀ z, AddCommGroup (NT z)] [∀ z, Module ℂ (NT z)]
    [TopologicalSpace (TotalSpace Unit NT)] [IsFiniteRank NT]
    (s : Iso (pull *ᵖ EF) NS) (t : Iso (pull *ᵖ FF) NT),
    ∃ d : CompactSupportTriple NS NT,
      d.compactSupportClass = targetClass ∧
      ∀ (z : (d.controlᶜ : Set V)) (w : EF (pull z.val)),
        d.boundary.linearEquiv z (s.linearEquiv z.val w) =
           t.linearEquiv z.val (formula (pull z.val) w)

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  isFiniteRank_associatedEquivariant tensorTopology isFiniteRank_tensor
  sumTopology isFiniteRank_sum isFiniteRank_pullback
  continuousSMul_orthogonalSphere continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent

universe nativeSource nativeTarget

/-- Transport the prescribed tensor boundary for the two given associated actions. -/
def HasAssociatedActionSumTransport {G P B X Y D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P] {projection : P → B}
    [hP : IsPrincipalBundle G projection] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace D] (f : C(X, B))
    [LocallyCompactSpace (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    [T2Space (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    {E₀ E₁ : X → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [TopologicalSpace (TotalSpace Unit E₀)] [TopologicalSpace (TotalSpace Unit E₁)]
    (coordinates : AssociatedBundle G (PrincipalBundlePullback f projection) Y ≃ₜ D)
    {F₀ F₁ : Y → Type*}
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (σ : EquivariantStructure G F₀) (τ : EquivariantStructure G F₁)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀)
    (q : Hom F₀ F₁)
    (qi : Hom F₁ F₀)
    (hqg : q.IsEquivariant σ τ)
    (hqig : qi.IsEquivariant τ σ)
    (targetClass : CompactSupportKZero D) : Prop :=
  letI := coordinates.t2Space
  letI := coordinates.symm.isOpenEmbedding.locallyCompactSpace
  let inverse : C(D, AssociatedBundle G (PrincipalBundlePullback f projection) Y) :=
    ⟨coordinates.symm, coordinates.symm.continuous⟩
  let j := associatedBundlePullbackProdMap («G» := G) («Y» := Y) (projection := projection) f
  let D₀ := AssociatedEquivariantFiber hP σ
  let D₁ := AssociatedEquivariantFiber hP τ
  let Q := associatedEquivariantHom hP σ τ q hqg
  let Qi := associatedEquivariantHom hP τ σ qi hqig
  let Source := fun z : X × AssociatedBundle G P Y ↦
    (((ContinuousMap.fst : C(X × AssociatedBundle G P Y, X)) *ᵖ E₀) z ⊗[ℂ]
      ((ContinuousMap.snd : C(X × AssociatedBundle G P Y, AssociatedBundle G P Y)) *ᵖ D₀) z) ×
    (((ContinuousMap.fst : C(X × AssociatedBundle G P Y, X)) *ᵖ E₁) z ⊗[ℂ]
      ((ContinuousMap.snd : C(X × AssociatedBundle G P Y, AssociatedBundle G P Y)) *ᵖ D₁) z)
  let Target := fun z : X × AssociatedBundle G P Y ↦
    (((ContinuousMap.fst : C(X × AssociatedBundle G P Y, X)) *ᵖ E₁) z ⊗[ℂ]
      ((ContinuousMap.snd : C(X × AssociatedBundle G P Y, AssociatedBundle G P Y)) *ᵖ D₀) z) ×
    (((ContinuousMap.fst : C(X × AssociatedBundle G P Y, X)) *ᵖ E₀) z ⊗[ℂ]
      ((ContinuousMap.snd : C(X × AssociatedBundle G P Y, AssociatedBundle G P Y)) *ᵖ D₁) z)
  let formula (x : AssociatedBundle G (PrincipalBundlePullback f projection) Y) :
      Source (j x) →ₗ[ℂ] Target (j x) :=
    reciprocalTensorSymbol
      (E₀ := E₀ (j x).1) (E₁ := E₁ (j x).1) (F₀ := D₀ (j x).2) (F₁ := D₁ (j x).2)
      (p.linearMap (j x).1) (pi.linearMap (j x).1) (Q.linearMap (j x).2) (Qi.linearMap (j x).2)
  HasTransportedCompactSupportBoundary.{_, _, _, _, nativeSource, nativeTarget}
    inverse (j *ᵖ Source) (j *ᵖ Target) formula targetClass

/-- The original associated tensor boundary transported into specified native bundles. -/
def HasAssociatedHermitianSumTransport {G P B X Y D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P] {projection : P → B}
    [hP : IsPrincipalBundle G projection] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace D] (f : C(X, B))
    [LocallyCompactSpace (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    [T2Space (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    {E₀ E₁ : X → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [TopologicalSpace (TotalSpace Unit E₀)] [TopologicalSpace (TotalSpace Unit E₁)]
    (coordinates : AssociatedBundle G (PrincipalBundlePullback f projection) Y ≃ₜ D)
    (b : EquivariantSupportBundleTriple G Y)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀)
    (q : Hom b.1.source.Fiber b.1.target.Fiber)
    (qi : Hom b.1.target.Fiber b.1.source.Fiber)
    (hqg : q.IsEquivariant b.2.sourceAction b.2.targetAction)
    (hqig : qi.IsEquivariant b.2.targetAction b.2.sourceAction)
    (targetClass : CompactSupportKZero D) : Prop :=
  HasAssociatedActionSumTransport.{nativeSource, nativeTarget, _, _, _, _, _, _, _, _, _, _}
    f coordinates b.2.sourceAction b.2.targetAction p pi q qi hqg hqig targetClass

private theorem exists_associatedHermitianSumTransport {G P B X Y D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P] {projection : P → B}
    [hP : IsPrincipalBundle G projection] [MulAction G Y] [ContinuousSMul G Y]
    [CompactSpace B] [T2Space B] [LocallyCompactSpace X] [T2Space X]
    [LocallyCompactSpace Y] [T2Space Y] [TopologicalSpace D] (f : C(X, B))
    [LocallyCompactSpace (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    [T2Space (AssociatedBundle G (PrincipalBundlePullback f projection) Y)]
    (coordinates : AssociatedBundle G (PrincipalBundlePullback f projection) Y ≃ₜ D)
    {E₀ E₁ : X → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
    [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
    (a : CompactSupportTriple E₀ E₁)
    (b : EquivariantSupportBundleTriple G Y)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (k₀ : ContinuousHermitianMetric b.1.source.Fiber)
    (k₁ : ContinuousHermitianMetric b.1.target.Fiber)
    (hk₀ : ∀ (g : G) (y : Y) (u v : b.1.source.Fiber y),
      (k₀.toCore (g • y)).inner (b.2.sourceAction.linearMap g y u)
        (b.2.sourceAction.linearMap g y v) = (k₀.toCore y).inner u v)
    (hk₁ : ∀ (g : G) (y : Y) (u v : b.1.target.Fiber y),
      (k₁.toCore (g • y)).inner (b.2.targetAction.linearMap g y u)
        (b.2.targetAction.linearMap g y v) = (k₁.toCore y).inner u v)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀)
    (q : Hom b.1.source.Fiber b.1.target.Fiber)
    (qi : Hom b.1.target.Fiber b.1.source.Fiber)
    (hp : ∀ x u v, (h₁ x).inner (p.linearMap x u) v =
      (h₀ x).inner u (pi.linearMap x v))
    (hq : ∀ y u v, (k₁.toCore y).inner (q.linearMap y u) v =
      (k₀.toCore y).inner u (qi.linearMap y v))
    (hqg : q.IsEquivariant b.2.sourceAction b.2.targetAction)
    (hqig : qi.IsEquivariant b.2.targetAction b.2.sourceAction)
    (ha : ∀ x : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv x).toLinearMap = p.linearMap x.val)
    (hb : ∀ y : (b.1.datum.controlᶜ : Set Y),
      (b.1.datum.boundary.linearEquiv y).toLinearMap = q.linearMap y.val)
    (targetClass : CompactSupportKZero D)
    (hClass :
      letI := coordinates.t2Space
      letI := coordinates.symm.isOpenEmbedding.locallyCompactSpace
      compactSupportKZeroPullback ⟨coordinates.symm, coordinates.symm.continuous⟩
        coordinates.symm.isProperMap
        (associatedSupportTwistedProduct («G» := G) (projection := projection) f
          a.compactSupportClass b.kZeroClass) = targetClass) :
    HasAssociatedHermitianSumTransport.{nativeSource, nativeTarget, _, _, _, _, _, _, _, _}
      f coordinates b p pi q qi hqg hqig targetClass := by
  let := associatedBundle_t2Space («Y» := Y) hP
  let := associatedBundle_locallyCompactSpace («Y» := Y) hP
  let := coordinates.t2Space
  let := coordinates.symm.isOpenEmbedding.locallyCompactSpace
  have originalProduct := exists_associatedHermitianTwistedProduct (projection := projection)
    f a b h₀ h₁ k₀ k₁ hk₀ hk₁ p pi q qi hp hq hqg hqig ha hb
  dsimp (config := { zeta := true, zetaHave := true }) only at originalProduct
  unfold HasAssociatedHermitianSumTransport HasAssociatedActionSumTransport
  intro inverse j D₀ D₁ Q Qi Source Target formula
  unfold HasTransportedCompactSupportBoundary
  intro NS NT _ _ _ _ _ _ _ _ s t
  obtain ⟨d, hdClass, hdBoundary⟩ := transport_exists_boundary
    (EF := j *ᵖ Source) (FF := j *ᵖ Target)
    (formula := formula)
    (c := associatedSupportTwistedProduct («G» := G) (projection := projection) f
      a.compactSupportClass b.kZeroClass)
    (pred := fun d ↦ d.control = j ⁻¹'
      (a.control ×ˢ associatedControl G P Y b.1.datum.control))
    originalProduct inverse coordinates.symm.isProperMap NS NT s t
  exact ⟨d, hdClass.trans hClass, hdBoundary⟩

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "X" => CotangentTotalSpace (n := n) (M := B)
local notation "Y" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
local notation "f" => cotangentProjection (n := n) (M := B)
local notation "W" => AssociatedBundle G (PrincipalBundlePullback f projection) Y
local notation "CotFiber" => fun z : Z ↦ TangentSpace 𝓘(ℝ, En × Er) z →L[ℝ] ℝ
local notation "NativeCot" => TotalSpace ((En × Er) →L[ℝ] ℝ) CotFiber

variable {E₀ E₁ : CotangentTotalSpace (n := n) (M := B) → Type*}
  [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
  [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]

omit [CompactSpace B] in
private theorem associatedSpherePullback_separation (principal : IsPrincipalBundle G projection) :
    T2Space W ∧ LocallyCompactSpace W := by
  let := principal
  let pullback := isPrincipalBundle_pullback («G» := G) (projection := projection) f
  exact ⟨associatedBundle_t2Space («Y» := Y) pullback,
    associatedBundle_locallyCompactSpace («Y» := Y) pullback⟩

/-- The original associated Hermitian product retains its full boundary in specified bundles. -/
theorem exists_associatedSphereHermitianSumTransport
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (a : CompactSupportTriple E₀ E₁)
    (b : EquivariantSupportBundleTriple G Y)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (k₀ : ContinuousHermitianMetric b.1.source.Fiber)
    (k₁ : ContinuousHermitianMetric b.1.target.Fiber)
    (hk₀ : ∀ (g : G) (y : Y) (u v : b.1.source.Fiber y),
      (k₀.toCore (g • y)).inner (b.2.sourceAction.linearMap g y u)
        (b.2.sourceAction.linearMap g y v) = (k₀.toCore y).inner u v)
    (hk₁ : ∀ (g : G) (y : Y) (u v : b.1.target.Fiber y),
      (k₁.toCore (g • y)).inner (b.2.targetAction.linearMap g y u)
        (b.2.targetAction.linearMap g y v) = (k₁.toCore y).inner u v)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀)
    (q : Hom b.1.source.Fiber b.1.target.Fiber)
    (qi : Hom b.1.target.Fiber b.1.source.Fiber)
    (hp : ∀ x u v, (h₁ x).inner (p.linearMap x u) v =
      (h₀ x).inner u (pi.linearMap x v))
    (hq : ∀ y u v, (k₁.toCore y).inner (q.linearMap y u) v =
      (k₀.toCore y).inner u (qi.linearMap y v))
    (hqg : q.IsEquivariant b.2.sourceAction b.2.targetAction)
    (hqig : qi.IsEquivariant b.2.targetAction b.2.sourceAction)
    (ha : ∀ x : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv x).toLinearMap = p.linearMap x.val)
    (hb : ∀ y : (b.1.datum.controlᶜ : Set Y),
      (b.1.datum.boundary.linearEquiv y).toLinearMap = q.linearMap y.val) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := associatedBundle_t2Space («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_locallyCompactSpace («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_t2Space («Y» := Y) S.toIsPrincipalBundle
    letI := associatedBundle_locallyCompactSpace («Y» := Y) S.toIsPrincipalBundle
    let e := associatedSphereCotangentHomeomorph S H
    HasAssociatedHermitianSumTransport.{nativeSource, nativeTarget, _, _, _, _, _, _, _, _}
      f e b p pi q qi hqg hqig
      (associatedSphereTwistedProduct S a.compactSupportClass b.kZeroClass) := by
  let := S.toIsPrincipalBundle
  have separation := associatedSpherePullback_separation (n := n) (r := r)
    (projection := projection) S.toIsPrincipalBundle
  let := separation.1
  let := separation.2
  intro e
  refine exists_associatedHermitianSumTransport f e a b h₀ h₁ k₀ k₁ hk₀ hk₁
    p pi q qi hp hq hqg hqig ha hb _ ?_
  exact (congrArg (fun product ↦ product a.compactSupportClass b.kZeroClass)
    (associatedSphereTwistedProduct_eq_of_horizontalLift S H)).symm

/-- The same Hermitian transport expressed using the specified equivariant boundary bundles. -/
theorem exists_associatedSphereHermitianSumTransport_of_boundary
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (a : CompactSupportTriple E₀ E₁)
    {F₀ F₁ : Y → Type}
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (σ : EquivariantStructure G F₀) (τ : EquivariantStructure G F₁)
    (b : CompactSupportTriple F₀ F₁) (hbEquivariant : b.IsEquivariant σ τ)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (k₀ : ContinuousHermitianMetric F₀) (k₁ : ContinuousHermitianMetric F₁)
    (hk₀ : ∀ (g : G) (y : Y) (u v : F₀ y),
      (k₀.toCore (g • y)).inner (σ.linearMap g y u)
        (σ.linearMap g y v) = (k₀.toCore y).inner u v)
    (hk₁ : ∀ (g : G) (y : Y) (u v : F₁ y),
      (k₁.toCore (g • y)).inner (τ.linearMap g y u)
        (τ.linearMap g y v) = (k₁.toCore y).inner u v)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀) (q : Hom F₀ F₁) (qi : Hom F₁ F₀)
    (hp : ∀ x u v, (h₁ x).inner (p.linearMap x u) v = (h₀ x).inner u (pi.linearMap x v))
    (hq : ∀ y u v, (k₁.toCore y).inner (q.linearMap y u) v =
      (k₀.toCore y).inner u (qi.linearMap y v))
    (hqg : q.IsEquivariant σ τ) (hqig : qi.IsEquivariant τ σ)
    (ha : ∀ x : (a.controlᶜ : Set X), (a.boundary.linearEquiv x).toLinearMap = p.linearMap x.val)
    (hb : ∀ y : (b.controlᶜ : Set Y), (b.boundary.linearEquiv y).toLinearMap = q.linearMap y.val)
    (aClass : CompactSupportKZero X) (bClass : EquivariantSupportTripleKZero G Y)
    (haClass : a.compactSupportClass = aClass)
    (hbClass : (EquivariantSupportBundleTriple.ofBoundary (FiniteBundle.ofFamily F₀)
      (FiniteBundle.ofFamily F₁) b σ τ hbEquivariant).kZeroClass = bClass) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := associatedBundle_t2Space («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_locallyCompactSpace («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_t2Space («Y» := Y) S.toIsPrincipalBundle
    letI := associatedBundle_locallyCompactSpace («Y» := Y) S.toIsPrincipalBundle
    let e := associatedSphereCotangentHomeomorph S H
    HasAssociatedActionSumTransport.{nativeSource, nativeTarget, _, _, _, _, _, _, _, _, _, _}
      f e σ τ p pi q qi hqg hqig
      (associatedSphereTwistedProduct S aClass bClass) := by
  let bBundle := EquivariantSupportBundleTriple.ofBoundary (FiniteBundle.ofFamily F₀)
    (FiniteBundle.ofFamily F₁) b σ τ hbEquivariant
  let := S.toIsPrincipalBundle
  have separation := associatedSpherePullback_separation (n := n) (r := r)
    (projection := projection) S.toIsPrincipalBundle
  let := separation.1
  let := separation.2
  intro e
  have hclass := congrArg₂ (fun u v ↦ associatedSphereTwistedProduct S u v) haClass hbClass
  have htwisted := (congrArg (fun product ↦ product a.compactSupportClass bBundle.kZeroClass)
    (associatedSphereTwistedProduct_eq_of_horizontalLift S H)).symm
  have transport := exists_associatedHermitianSumTransport.{nativeSource, nativeTarget}
    f e a bBundle h₀ h₁ k₀ k₁ hk₀ hk₁ p pi q qi hp hq hqg hqig ha hb
    (associatedSphereTwistedProduct S aClass bClass) (htwisted.trans hclass)
  unfold HasAssociatedHermitianSumTransport at transport
  exact transport


/-- Assemble the supported Hermitian comparison from the two certified boundary packets. -/
theorem exists_associatedSphereHermitianSumTransport_of_packets
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    {F₀ F₁ : Y → Type}
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (σ : EquivariantStructure G F₀) (τ : EquivariantStructure G F₁)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (k₀ : ContinuousHermitianMetric F₀) (k₁ : ContinuousHermitianMetric F₁)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀) (q : Hom F₀ F₁) (qi : Hom F₁ F₀)
    (pairings :
      (∀ (g : G) (y : Y) (u v : F₀ y),
        (k₀.toCore (g • y)).inner (σ.linearMap g y u)
          (σ.linearMap g y v) = (k₀.toCore y).inner u v) ∧
      (∀ (g : G) (y : Y) (u v : F₁ y),
        (k₁.toCore (g • y)).inner (τ.linearMap g y u)
          (τ.linearMap g y v) = (k₁.toCore y).inner u v) ∧
      (∀ x u v, (h₁ x).inner (p.linearMap x u) v = (h₀ x).inner u (pi.linearMap x v)) ∧
      (∀ y u v, (k₁.toCore y).inner (q.linearMap y u) v =
        (k₀.toCore y).inner u (qi.linearMap y v)) ∧
      q.IsEquivariant σ τ ∧ qi.IsEquivariant τ σ)
    (aClass : CompactSupportKZero X) (bClass : EquivariantSupportTripleKZero G Y)
    (aControl : Set X) (bControl : Set Y)
    (packets :
      (∃ a : CompactSupportTriple E₀ E₁, a.control = aControl ∧
        a.compactSupportClass = aClass ∧
        ∀ x : (a.controlᶜ : Set X), (a.boundary.linearEquiv x).toLinearMap = p.linearMap x.val) ∧
      (∃ b : CompactSupportTriple F₀ F₁, b.control = bControl ∧
        ∃ hb : b.IsEquivariant σ τ,
          (∀ y : (b.controlᶜ : Set Y), (b.boundary.linearEquiv y).toLinearMap = q.linearMap y.val) ∧
          (EquivariantSupportBundleTriple.ofBoundary (FiniteBundle.ofFamily F₀)
            (FiniteBundle.ofFamily F₁) b σ τ hb).kZeroClass = bClass)) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := associatedBundle_t2Space («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_locallyCompactSpace («Y» := Y)
      (isPrincipalBundle_pullback («G» := G) (projection := projection) f)
    letI := associatedBundle_t2Space («Y» := Y) S.toIsPrincipalBundle
    letI := associatedBundle_locallyCompactSpace («Y» := Y) S.toIsPrincipalBundle
    let e := associatedSphereCotangentHomeomorph S H
    HasAssociatedActionSumTransport.{nativeSource, nativeTarget, _, _, _, _, _, _, _, _, _, _}
      f e σ τ p pi q qi pairings.2.2.2.2.1 pairings.2.2.2.2.2
      (associatedSphereTwistedProduct S aClass bClass) := by
  obtain ⟨hk₀, hk₁, hp, hq, hqg, hqig⟩ := pairings
  obtain ⟨⟨a, _, haClass, ha⟩, ⟨b, _, hbEquivariant, hbBoundary, hbClass⟩⟩ := packets
  exact exists_associatedSphereHermitianSumTransport_of_boundary.{nativeSource, nativeTarget}
    S H a σ τ b hbEquivariant h₀ h₁ k₀ k₁ hk₀ hk₁ p pi q qi hp hq hqg hqig ha hbBoundary
    aClass bClass haClass hbClass

end AtiyahSinger
