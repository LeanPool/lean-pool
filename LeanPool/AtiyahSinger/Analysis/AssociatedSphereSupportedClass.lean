/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedSphereHermitianSumTransport
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolSupport
public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffTensorGlobalHomotopy
public import LeanPool.AtiyahSinger.Analysis.OperatorSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentBoundaryTransport
public import LeanPool.AtiyahSinger.Topology.CotangentModelSupportTransport
public import LeanPool.AtiyahSinger.Algebra.GradedProductCutoff
public import LeanPool.AtiyahSinger.Topology.BundleIsoAffineHomotopy
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback
public import LeanPool.AtiyahSinger.Topology.AssociatedSphereTwistedProduct

/-!
# The supported class of the same native cutoff matrix

Public module ID: M0131.

The original homogeneous factors and their specified full tails determine the
initial supported product. For positive parameters below a common threshold,
the complete affine factor path identifies this product in its actual cotangent
model with the class of the supplied native homogeneous cutoff symbol.
Both native bundles and both sum isomorphisms are supplied unchanged.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology

variable {n r d e : ℕ} {ι P B : Type*} [Fintype ι] [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  {F F' : OrthogonalSphere r → Type}
  [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℂ (F y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin d)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin d)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin d)) F]
  [IsSmoothComplexBundle (n := r) (r := d) F]
  [∀ y, NormedAddCommGroup (F' y)] [∀ y, NormedSpace ℂ (F' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin e)) F')]
  [FiberBundle (EuclideanSpace ℂ (Fin e)) F']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin e)) F']
  [IsSmoothComplexBundle (n := r) (r := e) F']
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

local notation "H" => EuclideanSpace ℝ (Fin (n + r))

variable [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable {a a' : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  (E : B → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

variable [CompactSpace
  (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "Sphere" => OrthogonalSphere r
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := Sphere)

attribute [local instance] continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent tensorTopology sumTopology
  isFiniteRank_tensor isFiniteRank_sum isFiniteRank_pullback isFiniteRank_associatedEquivariant

private theorem exists_fullSymbolSupport_of_tail {dimension rankSource rankTarget : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [CompactSpace M]
    {Source Target : M → Type*}
    [∀ x, NormedAddCommGroup (Source x)] [∀ x, NormedSpace ℂ (Source x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin rankSource)) Source)]
    [FiberBundle (EuclideanSpace ℂ (Fin rankSource)) Source]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin rankSource)) Source]
    [∀ x, NormedAddCommGroup (Target x)] [∀ x, NormedSpace ℂ (Target x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin rankTarget)) Target)]
    [FiberBundle (EuclideanSpace ℂ (Fin rankTarget)) Target]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin rankTarget)) Target]
    (a : homogeneousGlobalSymbolSpace (n := dimension) (r := rankSource) (q := rankTarget)
      Source Target 1)
    (hi : IsEllipticGlobalSymbol Source Target a.val)
    (g : SmoothCotangentMetric (n := dimension) (M := M))
    (b : globalSymbolSpace (n := dimension) (r := rankSource) (q := rankTarget) Source Target 1)
    (hb : ∀ x ξ, 1 ≤ g.length x ξ → b.val x ξ = a.val x ξ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin rankSource)) Source
    letI := modelTopology (EuclideanSpace ℂ (Fin rankTarget)) Target
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin rankSource)) Source
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin rankTarget)) Target
    let p := cotangentProjection (n := dimension) (M := M)
    ∃ t : CompactSupportTriple ((p : _ → M) *ᵖ Source) ((p : _ → M) *ᵖ Target),
      t.control = {z | g.length z.proj z.snd ≤ 1} ∧
      t.compactSupportClass = homogeneousSymbolKClass 1 a hi ∧
      ∀ z : (t.controlᶜ : Set (CotangentTotalSpace (n := dimension) (M := M))),
        (t.boundary.linearEquiv z).toLinearMap = (fullSymbolBundleHom b).linearMap z.val := by
  let := modelTopology (EuclideanSpace ℂ (Fin rankSource)) Source
  let := modelTopology (EuclideanSpace ℂ (Fin rankTarget)) Target
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin rankSource)) Source
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin rankTarget)) Target
  intro p
  let aOriginal := ellipticSymbolTriple a.val a.property.1.continuous hi
  let K : Set (CotangentTotalSpace (n := dimension) (M := M)) := {z | g.length z.proj z.snd ≤ 1}
  have hK : IsCompact K := g.isCompact_sublevel 1
  have haK : aOriginal.control ⊆ K := by
    intro z hz
    change z.snd = 0 at hz
    change g.length z.proj z.snd ≤ 1
    rw [hz]
    simp only [SmoothCotangentMetric.length, map_zero, Real.sqrt_zero, zero_le_one]
  let t := aOriginal.enlarge K hK haK
  refine ⟨t, rfl, aOriginal.compactSupportClass_enlarge K hK haK, ?_⟩
  intro z
  apply LinearMap.ext
  intro w
  have htail := hb z.val.proj z.val.snd (le_of_lt (lt_of_not_ge z.property))
  exact (aOriginal.enlarge_apply K hK haK z w).trans
    ((ellipticSymbolTriple_boundary_apply a.val a.property.1.continuous hi
      ⟨z.val, fun hz ↦ z.property (haK hz)⟩ w).trans
      (congrArg (fun L : Source z.val.proj →L[ℂ] Target z.val.proj ↦ L w) htail.symm))

private theorem reciprocalTensorSymbol_affine
    {V₀ : Type _} {V₁ : Type _} {W₀ : Type _} {W₁ : Type _}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (a b : ℂ) (p₀ p₁ : V₀ →ₗ[ℂ] V₁) (pi₀ pi₁ : V₁ →ₗ[ℂ] V₀)
    (q₀ q₁ : W₀ →ₗ[ℂ] W₁) (qi₀ qi₁ : W₁ →ₗ[ℂ] W₀) :
    a • reciprocalTensorSymbol p₀ pi₀ q₀ qi₀ +
        b • reciprocalTensorSymbol p₁ pi₁ q₁ qi₁ =
      reciprocalTensorSymbol (a • p₀ + b • p₁) (a • pi₀ + b • pi₁)
        (a • q₀ + b • q₁) (a • qi₀ + b • qi₁) := by
  apply LinearMap.ext
  intro w
  apply Prod.ext
  all_goals
    simp only [reciprocalTensorSymbol, TensorProduct.map_add_left,
      TensorProduct.map_add_right, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.prod_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Function.prod, LinearMap.coprod_apply, LinearMap.neg_apply]
    simp [smul_add, add_comm, add_left_comm, add_assoc]

private theorem reciprocalSupportClass_eq_of_affine
    {Space : Type*} [TopologicalSpace Space] [LocallyCompactSpace Space] [T2Space Space]
    {A A' D D' Source Target : Space → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [IsFiniteRank Source]
    [TopologicalSpace (TotalSpace Unit Target)] [IsFiniteRank Target]
    (a b : CompactSupportTriple Source Target)
    (e : ∀ z, ((A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)) ≃ₗ[ℂ] Source z)
    (f : ∀ z, ((A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)) ≃ₗ[ℂ] Target z)
    (p₀ p₁ : ∀ z, A z →ₗ[ℂ] A' z) (pi₀ pi₁ : ∀ z, A' z →ₗ[ℂ] A z)
    (q₀ q₁ : ∀ z, D z →ₗ[ℂ] D' z) (qi₀ qi₁ : ∀ z, D' z →ₗ[ℂ] D z)
    (length : Space → ℝ) (RPath Rtail : ℝ)
    (hcompact : ∀ R : ℝ, IsCompact {z | length z ≤ R})
    (ha : ∀ (z : (a.controlᶜ : Set Space))
      (w : (A z.val ⊗[ℂ] D z.val) × (A' z.val ⊗[ℂ] D' z.val)),
      a.boundary.linearEquiv z (e z.val w) =
      f z.val (reciprocalTensorSymbol (p₀ z.val) (pi₀ z.val) (q₀ z.val) (qi₀ z.val) w))
    (hb : ∀ (z : (b.controlᶜ : Set Space)), Rtail ≤ length z.val →
      ∀ (w : (A z.val ⊗[ℂ] D z.val) × (A' z.val ⊗[ℂ] D' z.val)),
        b.boundary.linearEquiv z (e z.val w) =
        f z.val (reciprocalTensorSymbol (p₁ z.val) (pi₁ z.val) (q₁ z.val) (qi₁ z.val) w))
    (hpath : ∀ (s : unitInterval) (z : Space), RPath ≤ length z →
      Function.Bijective (reciprocalTensorSymbol
        ((1 - (s : ℂ)) • p₀ z + (s : ℂ) • p₁ z)
        ((1 - (s : ℂ)) • pi₀ z + (s : ℂ) • pi₁ z)
        ((1 - (s : ℂ)) • q₀ z + (s : ℂ) • q₁ z)
        ((1 - (s : ℂ)) • qi₀ z + (s : ℂ) • qi₁ z))) :
    a.compactSupportClass = b.compactSupportClass := by
  let radius := max RPath Rtail
  let control := a.control ∪ b.control ∪ {z | length z ≤ radius}
  have hcontrol : IsCompact control :=
    (a.isCompact_control.union b.isCompact_control).union (hcompact radius)
  have haControl : a.control ⊆ control := Set.subset_union_left.trans Set.subset_union_left
  have hbControl : b.control ⊆ control := Set.subset_union_right.trans Set.subset_union_left
  have hradius (z : (controlᶜ : Set Space)) : radius ≤ length z.val :=
    le_of_lt (lt_of_not_ge fun h ↦ z.property (Or.inr h))
  have hhomotopy : a.Homotopic b := by
    apply a.homotopic_of_affine b control hcontrol haControl hbControl
    intro s z
    let matrix := reciprocalTensorSymbol
      ((1 - (s : ℂ)) • p₀ z.val + (s : ℂ) • p₁ z.val)
      ((1 - (s : ℂ)) • pi₀ z.val + (s : ℂ) • pi₁ z.val)
      ((1 - (s : ℂ)) • q₀ z.val + (s : ℂ) • q₁ z.val)
      ((1 - (s : ℂ)) • qi₀ z.val + (s : ℂ) • qi₁ z.val)
    have hmatrix :
        (1 - (s : ℂ)) • reciprocalTensorSymbol (p₀ z.val) (pi₀ z.val) (q₀ z.val) (qi₀ z.val) +
          (s : ℂ) • reciprocalTensorSymbol (p₁ z.val) (pi₁ z.val) (q₁ z.val) (qi₁ z.val) =
            matrix :=
      reciprocalTensorSymbol_affine (1 - (s : ℂ)) (s : ℂ)
        (p₀ z.val) (p₁ z.val) (pi₀ z.val) (pi₁ z.val) (q₀ z.val) (q₁ z.val) (qi₀ z.val) (qi₁ z.val)
    have haValue (w) :
        (a.enlarge control hcontrol haControl).boundary.linearEquiv z (e z.val w) =
          f z.val (reciprocalTensorSymbol (p₀ z.val) (pi₀ z.val) (q₀ z.val) (qi₀ z.val) w) :=
      (a.enlarge_apply control hcontrol haControl z _).trans
        (ha ⟨z.val, fun h ↦ z.property (haControl h)⟩ w)
    have hbValue (w) :
        (b.enlarge control hcontrol hbControl).boundary.linearEquiv z (e z.val w) =
          f z.val (reciprocalTensorSymbol (p₁ z.val) (pi₁ z.val) (q₁ z.val) (qi₁ z.val) w) :=
      (b.enlarge_apply control hcontrol hbControl z _).trans
        (hb ⟨z.val, fun h ↦ z.property (hbControl h)⟩ ((le_max_right _ _).trans (hradius z)) w)
    have hboundary :
        (1 - (s : ℂ)) •
            ((a.enlarge control hcontrol haControl).boundary.linearEquiv z).toLinearMap +
          (s : ℂ) • ((b.enlarge control hcontrol hbControl).boundary.linearEquiv z).toLinearMap =
          (f z.val).toLinearMap.comp (matrix.comp (e z.val).symm.toLinearMap) := by
      apply LinearMap.ext
      intro w
      obtain ⟨w, rfl⟩ := (e z.val).surjective w
      change (1 - (s : ℂ)) • (a.enlarge control hcontrol haControl).boundary.linearEquiv z
          (e z.val w) + (s : ℂ) •
          (b.enlarge control hcontrol hbControl).boundary.linearEquiv z (e z.val w) =
          f z.val (matrix ((e z.val).symm (e z.val w)))
      rw [(e z.val).symm_apply_apply, haValue, hbValue]
      have hvalue := congrArg (f z.val) (LinearMap.congr_fun hmatrix w)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul] at hvalue
      exact hvalue
    rw [hboundary]
    exact (f z.val).bijective.comp
      ((hpath s z.val ((le_max_left _ _).trans (hradius z))).comp (e z.val).symm.bijective)
  exact a.compactSupportClass_eq_of_homotopic b hhomotopy

/-- A common cutoff radius identifies each compatible native symbol with the prescribed class. -/
def HasNativeReciprocalCutoffClass {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M] [IsManifold (𝓡 dimension) ∞ M]
    [T2Space M] [CompactSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (pfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z)) (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z)) (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (gZ : SmoothCotangentMetric (n := dimension) (M := M))
    (targetClass : CompactSupportKZero (CotangentTotalSpace (n := dimension) (M := M))) : Prop :=
    ∃ εPath : ℝ, 0 < εPath ∧ εPath ≤ 1 ∧
      ∀ (Nplus Nminus : SmoothFiniteComplexBundle (n := dimension) M),
      letI := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
      ∀ (sumSource : Iso
          (fun z : M ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)) Nplus.Fiber)
        (sumTarget : Iso
          (fun z : M ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)) Nminus.Fiber)
        (ε : ℝ) (_hεpos : 0 < ε) (_hεPath : ε ≤ εPath)
        (pi : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
        (qi : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z),
        (∀ z ξ u v, (c₁ z).inner (pfFamily ε z ξ u) v = (c₀ z).inner u (pi z ξ v)) →
        (∀ z ξ u v, (d₁ z).inner (qfFamily ε z ξ u) v = (d₀ z).inner u (qi z ξ v)) →
      ∀ (qK : globalSymbolSpace (n := dimension) (r := Nplus.rank) (q := Nminus.rank)
            Nplus.Fiber Nminus.Fiber 1)
        (qKh : homogeneousGlobalSymbolSpace (n := dimension) (r := Nplus.rank) (q := Nminus.rank)
            Nplus.Fiber Nminus.Fiber 1)
        (hqKh : IsEllipticGlobalSymbol Nplus.Fiber Nminus.Fiber qKh.val)
        (Rtail : ℝ), 0 < Rtail →
        (∀ z ξ, Rtail ≤ gZ.length z ξ → qKh.val z ξ = qK.val z ξ) →
        (∀ z ξ w, qK.val z ξ (sumSource.linearEquiv z w) =
          sumTarget.linearEquiv z (reciprocalTensorSymbol
            (pfFamily ε z ξ) (pi z ξ) (qfFamily ε z ξ) (qi z ξ) w)) →
        homogeneousSymbolKClass 1 qKh hqKh =
          targetClass

open scoped Classical in
/-- The actual bundle and chart factors determine the native cutoff class property. -/
def HasAssociatedSphereSupportedClass
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let u := homogeneousSymbolKClass 1 p hpi
  let v := equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe
  let productClass := associatedSphereTwistedProduct S u v
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := d) F
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := e) F'
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  refine ∀ (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
    (JH : AtlasBundlePresentation A) (Rq : AtlasQuantizationPresentation A A')
    (b : ι → B) (c : ι → OpenPartialHomeomorph B En) (_hc : ∀ i, c i ∈ atlas En B)
    (θ : ι → En → ℝ) (_hθK : ∀ i, HasCompactSupport (θ i))
    (_hθchart : ∀ i, tsupport (θ i) ⊆ (c i).target)
    (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet), ?_
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  letI := (cotangentLinearModelHomeomorph split.symm Z).symm.t2Space
  letI := (cotangentLinearModelHomeomorph split.symm Z).isOpenEmbedding.locallyCompactSpace
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let Lq := fun j ↦ (Rq.patch j).toPiece (nativeAtlasGlobalSymbol 1 qfull)
  let pfFamily := PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol S E E' A C JH
  let AD := associatedSphereSmoothBundleAtlas S A σ hA
  let AD' := associatedSphereSmoothBundleAtlas S A' σ' hA'
  let CPv := fun i j ↦ associatedSphereProductChart S (b i) (c i) (Lq j).chart
  let qfFamily (ε : ℝ) (z : Z) (ξ : CotangentFiber (n := n + r) z) : D z →ₗ[ℂ] D' z :=
    ∑ i, ∑ j,
      let y := (associatedSphereTrivialization S (b i) z).2
      let cov := split (covectorInChart (CPv i j) z ξ)
      atlasAssociatedVerticalCutoffFactor AD AD'
        (b i, (Lq j).input.frameIndex) (b i, (Lq j).output.frameIndex) (CPv i j) z
        ((Lq j).symbol ((Lq j).chart y) cov.2)
        (θ i (c i (πS z))) ((Lq j).input.cutoff ((Lq j).chart y))
        ((Lq j).output.cutoff ((Lq j).chart y)) (productFrequencyCutoff ε ‖cov.2‖ ‖cov.1‖)
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  refine ∀ (gZ : SmoothCotangentMetric (n := n + r) (M := Z)),
    (∀ z : Z, (∑ i, if z ∈ (associatedSphereTrivialization S (b i)).source ∧
        (associatedSphereTrivialization S (b i) z).1 ∈ (c i).source then
      θ i (c i (associatedSphereTrivialization S (b i) z).1) else 0) = 1) → ?_
  letI : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E)) :=
    Pullback.TotalSpace.topologicalSpace Unit E πS
  letI : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E')) :=
    Pullback.TotalSpace.topologicalSpace Unit E' πS
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  letI : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E (πS z) ⊗[ℂ] D z) × (E' (πS z) ⊗[ℂ] D' z))) :=
    sumTopology (E := fun z : Z ↦ E (πS z) ⊗[ℂ] D z)
      (F := fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)
  letI : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E' (πS z) ⊗[ℂ] D z) × (E (πS z) ⊗[ℂ] D' z))) :=
    sumTopology (E := fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)
      (F := fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)
  exact HasNativeReciprocalCutoffClass (A := fun z ↦ E (πS z)) (A' := fun z ↦ E' (πS z))
    (D := D) (D' := D') pfFamily qfFamily c₀ c₁ d₀ d₁ gZ
    (compactSupportKZeroPullback
      ⟨(cotangentLinearModelHomeomorph split.symm Z).symm,
        (cotangentLinearModelHomeomorph split.symm Z).symm.continuous⟩
      (cotangentLinearModelHomeomorph split.symm Z).symm.isProperMap productClass)

omit [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
private def HasAssociatedSphereSupportPackets
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    let baseData := exists_fullSymbolSupport_of_tail (dimension := n) (M := B)
      (Source := E) (Target := E') p hpi gB pfull hptail
    let sphereData := exists_equivariantFullSymbolSupport_of_tail IG σ σ' 1 q hqi hqe g hlength
      1 (by positivity) qfull hqtail
    (type_of% baseData) ∧ (type_of% sphereData)

omit [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem prepares_associatedSphereSupportPackets
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ) :
    HasAssociatedSphereSupportPackets (E := E) (E' := E') (σ := σ) (σ' := σ')
      p hpi gB pfull hptail q hqi hqe g hlength qfull hqtail := by
  unfold HasAssociatedSphereSupportPackets
  intro baseData sphereData
  exact ⟨baseData, sphereData⟩

private def HasNativeReciprocalSupportClass
    {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M] [IsManifold (𝓡 dimension) ∞ M]
    [LocallyCompactSpace (CotangentTotalSpace (n := dimension) (M := M))]
    [T2Space (CotangentTotalSpace (n := dimension) (M := M))]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (p : ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (pi : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
    (q : ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (qi : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z)
    (targetClass : CompactSupportKZero (CotangentTotalSpace (n := dimension) (M := M))) : Prop :=
  ∀ (Nplus Nminus : SmoothFiniteComplexBundle (n := dimension) M),
    letI := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
    let pr := cotangentProjection (n := dimension) (M := M)
    letI := isFiniteRank_pullback (E := Nplus.Fiber) pr
    letI := isFiniteRank_pullback (E := Nminus.Fiber) pr
    ∀ (sumSource : Iso (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)) Nplus.Fiber)
      (sumTarget : Iso (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)) Nminus.Fiber),
      ∃ d : CompactSupportTriple (pr *ᵖ Nplus.Fiber) (pr *ᵖ Nminus.Fiber),
        d.compactSupportClass = targetClass ∧
        ∀ (z : CotangentTotalSpace (n := dimension) (M := M)) (hz : z ∉ d.control)
          (w : (A z.proj ⊗[ℂ] D z.proj) × (A' z.proj ⊗[ℂ] D' z.proj)),
          d.boundary.linearEquiv ⟨z, hz⟩ (sumSource.linearEquiv z.proj w) =
            sumTarget.linearEquiv z.proj
              (reciprocalTensorSymbol (p z.proj z.snd) (pi z.proj z.snd)
                (q z.proj z.snd) (qi z.proj z.snd) w)

private theorem HasNativeReciprocalSupportClass.of_model_transport
    {dimension : ℕ} {M Model U : Type*} [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ, Model) ∞ M]
    [T2Space M] [TopologicalSpace U]
    {EF FF : U → Type*}
    [∀ z, AddCommGroup (EF z)] [∀ z, Module ℂ (EF z)]
    [∀ z, AddCommGroup (FF z)] [∀ z, Module ℂ (FF z)]
    [tEF : TopologicalSpace (TotalSpace Unit EF)] [tFF : TopologicalSpace (TotalSpace Unit FF)]
    [LocallyCompactSpace
      (TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ))]
    [T2Space (TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ))]
    {pull : C(TotalSpace (Model →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ), U)}
    {formula : ∀ x, EF x →ₗ[ℂ] FF x} {originalClass : CompactSupportKZero _}
    (support : HasTransportedCompactSupportBoundary.{_, _, _, _, 0, 0}
      pull EF FF formula originalClass)
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [tNativeSource : TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [tNativeTarget : TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (e : Model ≃L[ℝ] EuclideanSpace ℝ (Fin dimension)) :
    let origProj : C(TotalSpace (Model →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ), M) :=
      ⟨TotalSpace.proj, FiberBundle.continuous_proj (Model →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ)⟩
    let NativeSource : M → Type _ := fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)
    let NativeTarget : M → Type _ := fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)
    letI := linearModelChartedSpace e M
    letI := isManifold_linearModelChartedSpace e M
    let c := cotangentLinearModelHomeomorph e M
    letI := c.symm.t2Space
    letI := c.isOpenEmbedding.locallyCompactSpace
    let Cot := CotangentTotalSpace (n := dimension) (M := M)
    let back : Cot → TotalSpace (Model →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ) :=
      fun z ↦ ⟨z.proj, z.snd.comp e.toContinuousLinearMap⟩
    ∀ (p : ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
      (pi : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
      (q : ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
      (qi : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z)
      (s : @Iso _ (pull *ᵖ EF) (origProj *ᵖ NativeSource) _ _ _ _
        (pullbackTotalSpaceTopology EF pull tEF)
        (pullbackTotalSpaceTopology NativeSource origProj tNativeSource))
      (t : @Iso _ (pull *ᵖ FF) (origProj *ᵖ NativeTarget) _ _ _ _
        (pullbackTotalSpaceTopology FF pull tFF)
        (pullbackTotalSpaceTopology NativeTarget origProj tNativeTarget)),
      (∀ (z : Cot) (w : EF (pull (back z))),
        t.linearEquiv (back z) (formula (pull (back z)) w) =
          reciprocalTensorSymbol (p z.proj z.snd) (pi z.proj z.snd)
            (q z.proj z.snd) (qi z.proj z.snd) (s.linearEquiv (back z) w)) →
      HasNativeReciprocalSupportClass p pi q qi
        (compactSupportKZeroPullback ⟨c.symm, c.symm.continuous⟩
          c.symm.isProperMap originalClass) := by
  intro origProj NativeSource NativeTarget
  let := linearModelChartedSpace e M
  let := isManifold_linearModelChartedSpace e M
  intro c
  let := c.symm.t2Space
  let := c.isOpenEmbedding.locallyCompactSpace
  intro Cot back p pi q qi s t hmatrix
  delta HasNativeReciprocalSupportClass
  intro Nplus Nminus
  let := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  intro pr
  let := isFiniteRank_pullback (E := Nplus.Fiber) pr
  let := isFiniteRank_pullback (E := Nminus.Fiber) pr
  intro sumSource sumTarget
  let := isFiniteRank_pullback (E := Nplus.Fiber) origProj
  let := isFiniteRank_pullback (E := Nminus.Fiber) origProj
  obtain ⟨d, hdclass, hdboundary⟩ := support (origProj *ᵖ Nplus.Fiber)
    (origProj *ᵖ Nminus.Fiber) (s.trans (sumSource.pullback origProj))
    (t.trans (sumTarget.pullback origProj))
  obtain ⟨d', hcontrol, hclass, hboundary⟩ :=
    exists_cotangentLinearModelSupportTriple e M Nplus.Fiber Nminus.Fiber d
  refine ⟨d', hclass.trans (congrArg (compactSupportKZeroPullback
    ⟨c.symm, c.symm.continuous⟩ c.symm.isProperMap) hdclass), ?_⟩
  intro z hz w
  have hback : back z ∉ d.control := by
    change z ∉ back ⁻¹' d.control
    rw [← hcontrol]
    exact hz
  obtain ⟨u, hu⟩ := (s.linearEquiv (back z)).surjective w
  have hmatrix' := hmatrix z u
  rw [hu] at hmatrix'
  have hsource := hdboundary ⟨back z, hback⟩ u
  change d.boundary.linearEquiv ⟨back z, hback⟩
    (sumSource.linearEquiv z.proj (s.linearEquiv (back z) u)) =
    sumTarget.linearEquiv z.proj (t.linearEquiv (back z) (formula (pull (back z)) u)) at hsource
  rw [hu, hmatrix'] at hsource
  exact (hboundary z hback hz (sumSource.linearEquiv z.proj w)).trans hsource

private def HasLinearActionComparison {Base Index : Type*}
    {EvenSource EvenTarget OddSource OddTarget : Base → Type*}
    [∀ z, AddCommGroup (EvenSource z)] [∀ z, Module ℂ (EvenSource z)]
    [∀ z, AddCommGroup (EvenTarget z)] [∀ z, Module ℂ (EvenTarget z)]
    [∀ z, AddCommGroup (OddSource z)] [∀ z, Module ℂ (OddSource z)]
    [∀ z, AddCommGroup (OddTarget z)] [∀ z, Module ℂ (OddTarget z)]
    (action : (∀ z, EvenSource z → EvenTarget z) →
      (∀ z, OddSource z → OddTarget z) → Prop)
    (back : Index → Base)
    (original : ∀ z, EvenSource (back z) →ₗ[ℂ] OddSource (back z))
    (native : ∀ z, EvenTarget (back z) →ₗ[ℂ] OddTarget (back z)) : Prop :=
  ∀ (source : ∀ z, EvenSource z →ₗ[ℂ] EvenTarget z)
    (target : ∀ z, OddSource z →ₗ[ℂ] OddTarget z),
    action (fun z w ↦ source z w) (fun z w ↦ target z w) →
    ∀ z w, target (back z) (original z w) = native z (source (back z) w)

private theorem HasNativeReciprocalSupportClass.of_model_transport_of_comparison
    {dimension : ℕ} {M Model U : Type*} [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ, Model) ∞ M]
    [T2Space M] [TopologicalSpace U]
    {EF FF : U → Type*}
    [∀ z, AddCommGroup (EF z)] [∀ z, Module ℂ (EF z)]
    [∀ z, AddCommGroup (FF z)] [∀ z, Module ℂ (FF z)]
    [tEF : TopologicalSpace (TotalSpace Unit EF)] [tFF : TopologicalSpace (TotalSpace Unit FF)]
    [LocallyCompactSpace
      (TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ))]
    [T2Space (TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ))]
    {pull : C(TotalSpace (Model →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ), U)}
    {formula : ∀ x, EF x →ₗ[ℂ] FF x} {originalClass : CompactSupportKZero _}
    (support : HasTransportedCompactSupportBoundary.{_, _, _, _, 0, 0}
      pull EF FF formula originalClass)
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [tNativeSource : TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [tNativeTarget : TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (e : Model ≃L[ℝ] EuclideanSpace ℝ (Fin dimension)) :
    let origProj : C(TotalSpace (Model →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ), M) :=
      ⟨TotalSpace.proj, FiberBundle.continuous_proj (Model →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ)⟩
    let NativeSource : M → Type _ := fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)
    let NativeTarget : M → Type _ := fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)
    letI := linearModelChartedSpace e M
    letI := isManifold_linearModelChartedSpace e M
    let c := cotangentLinearModelHomeomorph e M
    letI := c.symm.t2Space
    letI := c.isOpenEmbedding.locallyCompactSpace
    let Cot := CotangentTotalSpace (n := dimension) (M := M)
    let back : Cot → TotalSpace (Model →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ) :=
      fun z ↦ ⟨z.proj, z.snd.comp e.toContinuousLinearMap⟩
    let EvenSource := pull *ᵖ EF
    let OddSource := pull *ᵖ FF
    let EvenTarget := origProj *ᵖ NativeSource
    let OddTarget := origProj *ᵖ NativeTarget
    ∀ (p : ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
      (pi : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
      (q : ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
      (qi : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z)
      (evenCondition : (∀ z, EvenSource z → EvenTarget z) → Prop)
      (oddCondition : (∀ z, OddSource z → OddTarget z) → Prop)
      (action : (∀ z, EvenSource z → EvenTarget z) →
        (∀ z, OddSource z → OddTarget z) → Prop),
      HasGradedFiberComparison
        (tEvenSource := pullbackTotalSpaceTopology EF pull tEF)
        (tEvenTarget := pullbackTotalSpaceTopology NativeSource origProj tNativeSource)
        (tOddSource := pullbackTotalSpaceTopology FF pull tFF)
        (tOddTarget := pullbackTotalSpaceTopology NativeTarget origProj tNativeTarget)
        evenCondition oddCondition action →
      HasLinearActionComparison action back (fun z ↦ formula (pull (back z)))
        (fun z ↦ reciprocalTensorSymbol (p z.proj z.snd) (pi z.proj z.snd)
          (q z.proj z.snd) (qi z.proj z.snd)) →
      HasNativeReciprocalSupportClass p pi q qi
        (compactSupportKZeroPullback ⟨c.symm, c.symm.continuous⟩
          c.symm.isProperMap originalClass) := by
  intro origProj NativeSource NativeTarget
  let := linearModelChartedSpace e M
  let := isManifold_linearModelChartedSpace e M
  intro c
  let := c.symm.t2Space
  let := c.isOpenEmbedding.locallyCompactSpace
  intro Cot back EvenSource OddSource EvenTarget OddTarget p pi q qi evenCondition oddCondition
    action comparison matrixRule
  let : TopologicalSpace (TotalSpace Unit EvenSource) := pullbackTotalSpaceTopology EF pull tEF
  let : TopologicalSpace (TotalSpace Unit OddSource) := pullbackTotalSpaceTopology FF pull tFF
  let : TopologicalSpace (TotalSpace Unit EvenTarget) :=
    pullbackTotalSpaceTopology NativeSource origProj tNativeSource
  let : TopologicalSpace (TotalSpace Unit OddTarget) :=
    pullbackTotalSpaceTopology NativeTarget origProj tNativeTarget
  obtain ⟨source, target, _, _, hAction⟩ := comparison
  have hmatrix := matrixRule (fun z ↦ (source.linearEquiv z).toLinearMap)
    (fun z ↦ (target.linearEquiv z).toLinearMap) hAction
  exact HasNativeReciprocalSupportClass.of_model_transport support e p pi q qi source target hmatrix

private theorem HasNativeReciprocalSupportClass.of_associated_model_transport
    {dimension : ℕ} {M Model : Type*} [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ, Model) ∞ M]
    [T2Space M]
    {Acting Principal Base Domain Fiber : Type*}
    [Group Acting] [TopologicalSpace Acting] [IsTopologicalGroup Acting]
    [TopologicalSpace Principal] [TopologicalSpace Base]
    [TopologicalSpace Domain] [TopologicalSpace Fiber]
    [MulAction Actingᵐᵒᵖ Principal] [ContinuousSMul Actingᵐᵒᵖ Principal]
    {project : Principal → Base}
    [hP : IsPrincipalBundle Acting project] [MulAction Acting Fiber] [ContinuousSMul Acting Fiber]
    (f : C(Domain, Base))
    [LocallyCompactSpace (AssociatedBundle Acting (PrincipalBundlePullback f project) Fiber)]
    [T2Space (AssociatedBundle Acting (PrincipalBundlePullback f project) Fiber)]
    {E₀ E₁ : Domain → Type*}
    [addE₀ : ∀ x, AddCommGroup (E₀ x)] [modE₀ : ∀ x, Module ℂ (E₀ x)]
    [addE₁ : ∀ x, AddCommGroup (E₁ x)] [modE₁ : ∀ x, Module ℂ (E₁ x)]
    [TopologicalSpace (TotalSpace Unit E₀)] [TopologicalSpace (TotalSpace Unit E₁)]
    (coordinates : AssociatedBundle Acting (PrincipalBundlePullback f project) Fiber ≃ₜ
      TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ))
    {F₀ F₁ : Fiber → Type*}
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (action₀ : EquivariantStructure Acting F₀) (action₁ : EquivariantStructure Acting F₁)
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀)
    (q : Hom F₀ F₁)
    (qi : Hom F₁ F₀)
    (hqg : q.IsEquivariant action₀ action₁)
    (hqig : qi.IsEquivariant action₁ action₀)
    (targetClass : CompactSupportKZero
      (TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ)))
    (transport : HasAssociatedActionSumTransport.{0, 0, _, _, _, _, _, _, _, _, _, _}
      f coordinates action₀ action₁ p pi q qi hqg hqig targetClass) :
  let NativeCot := TotalSpace (Model →L[ℝ] ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ)
  let Raw := AssociatedBundle Acting (PrincipalBundlePullback f project) Fiber
  letI := coordinates.t2Space
  letI := coordinates.symm.isOpenEmbedding.locallyCompactSpace
  let inverse : C(NativeCot, Raw) :=
    ⟨coordinates.symm, coordinates.symm.continuous⟩
  let j := associatedBundlePullbackProdMap
    («G» := Acting) («Y» := Fiber) (projection := project) f
  let D₀ := AssociatedEquivariantFiber hP action₀
  let D₁ := AssociatedEquivariantFiber hP action₁
  let Q := associatedEquivariantHom hP action₀ action₁ q hqg
  let Qi := associatedEquivariantHom hP action₁ action₀ qi hqig
  let Paired := Domain × AssociatedBundle Acting Principal Fiber
  letI : TopologicalSpace (TotalSpace Unit (fun z : Paired ↦ E₀ z.1)) :=
    pullbackBundleTopology E₀ Prod.fst
  letI : TopologicalSpace (TotalSpace Unit (fun z : Paired ↦ E₁ z.1)) :=
    pullbackBundleTopology E₁ Prod.fst
  letI : TopologicalSpace (TotalSpace Unit (fun z : Paired ↦ D₀ z.2)) :=
    pullbackBundleTopology D₀ Prod.snd
  letI : TopologicalSpace (TotalSpace Unit (fun z : Paired ↦ D₁ z.2)) :=
    pullbackBundleTopology D₁ Prod.snd
  let Source := fun z : Paired ↦ (E₀ z.1 ⊗[ℂ] D₀ z.2) × (E₁ z.1 ⊗[ℂ] D₁ z.2)
  let Target := fun z : Paired ↦ (E₁ z.1 ⊗[ℂ] D₀ z.2) × (E₀ z.1 ⊗[ℂ] D₁ z.2)
  let productTopologies := gradedTensorTopologies
    (fun z : Paired ↦ E₀ z.1) (fun z : Paired ↦ E₁ z.1)
    (fun z : Paired ↦ D₀ z.2) (fun z : Paired ↦ D₁ z.2)
    (pullbackBundleTopology E₀ Prod.fst) (pullbackBundleTopology E₁ Prod.fst)
    (@pullbackBundleTopology Paired _ _ D₀ (associatedEquivariantTotalTopology hP action₀) Prod.snd)
    (@pullbackBundleTopology Paired _ _ D₁ (associatedEquivariantTotalTopology hP action₁) Prod.snd)
  ∀ (tSource : TopologicalSpace (TotalSpace Unit Source))
    (tTarget : TopologicalSpace (TotalSpace Unit Target))
    (_ : tSource = productTopologies.even)
    (_ : tTarget = productTopologies.odd),
    letI : TopologicalSpace (TotalSpace Unit Source) := tSource
    letI : TopologicalSpace (TotalSpace Unit Target) := tTarget
    let formula (x : Raw) :
        Source (j x) →ₗ[ℂ] Target (j x) :=
      reciprocalTensorSymbol
        (E₀ := E₀ (j x).1) (E₁ := E₁ (j x).1) (F₀ := D₀ (j x).2) (F₁ := D₁ (j x).2)
        (p.linearMap (j x).1) (pi.linearMap (j x).1) (Q.linearMap (j x).2) (Qi.linearMap (j x).2)
    ∀ (A A' D D' : M → Type*)
      [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
      [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
      [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
      [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)],
      let NativeSource : M → Type _ := fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)
      let NativeTarget : M → Type _ := fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)
      ∀ (tNativeSource : TopologicalSpace (TotalSpace Unit NativeSource))
        (tNativeTarget : TopologicalSpace (TotalSpace Unit NativeTarget))
        (e : Model ≃L[ℝ] EuclideanSpace ℝ (Fin dimension)),
        let origProj : C(NativeCot, M) := ⟨TotalSpace.proj,
          FiberBundle.continuous_proj (Model →L[ℝ] ℝ)
            (fun x : M ↦ TangentSpace 𝓘(ℝ, Model) x →L[ℝ] ℝ)⟩
        let EvenSource (z : NativeCot) := Source (j (inverse z))
        let OddSource (z : NativeCot) := Target (j (inverse z))
        let EvenTarget (z : NativeCot) := NativeSource z.proj
        let OddTarget (z : NativeCot) := NativeTarget z.proj
        letI := linearModelChartedSpace e M
        letI := isManifold_linearModelChartedSpace e M
        let c := cotangentLinearModelHomeomorph e M
        letI := c.symm.t2Space
        letI := c.isOpenEmbedding.locallyCompactSpace
        let Cot := CotangentTotalSpace (n := dimension) (M := M)
        let back : Cot → NativeCot := fun z ↦ ⟨z.proj, z.snd.comp e.toContinuousLinearMap⟩
        ∀ (pOriginal : ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
          (piOriginal : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
          (qOriginal : ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
          (qiOriginal : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z)
          (evenCondition : (∀ z, EvenSource z → EvenTarget z) → Prop)
          (oddCondition : (∀ z, OddSource z → OddTarget z) → Prop)
          (action : (∀ z, EvenSource z → EvenTarget z) →
            (∀ z, OddSource z → OddTarget z) → Prop),
          HasGradedPullbackComparison j inverse origProj tSource tTarget
            tNativeSource tNativeTarget evenCondition oddCondition action →
          HasLinearActionComparison action back (fun z ↦ formula (inverse (back z)))
            (fun z ↦ reciprocalTensorSymbol (pOriginal z.proj z.snd) (piOriginal z.proj z.snd)
              (qOriginal z.proj z.snd) (qiOriginal z.proj z.snd)) →
          letI := tNativeSource
          letI := tNativeTarget
          HasNativeReciprocalSupportClass pOriginal piOriginal qOriginal qiOriginal
            (compactSupportKZeroPullback ⟨c.symm, c.symm.continuous⟩
              c.symm.isProperMap targetClass) := by
  intro NativeCot Raw inverse j D₀ D₁ Q Qi Paired Source Target productTopologies
    tSource tTarget hSource hTarget formula A A' D D'
    addA moduleA addA' moduleA' addD moduleD addD' moduleD'
    NativeSource NativeTarget tNativeSource tNativeTarget e origProj
    EvenSource OddSource EvenTarget OddTarget
  let := linearModelChartedSpace e M
  let := isManifold_linearModelChartedSpace e M
  intro c
  let := c.symm.t2Space
  let := c.isOpenEmbedding.locallyCompactSpace
  intro Cot back pOriginal piOriginal qOriginal qiOriginal evenCondition oddCondition action
    comparison matrixRule
  have supported : HasTransportedCompactSupportBoundary.{_, _, _, _, 0, 0}
      inverse (j *ᵖ Source) (j *ᵖ Target) formula targetClass := by
    subst tSource
    subst tTarget
    unfold HasAssociatedActionSumTransport at transport
    exact transport
  exact @HasNativeReciprocalSupportClass.of_model_transport_of_comparison
    dimension M Model Raw
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance
    (j *ᵖ Source) (j *ᵖ Target) inferInstance inferInstance inferInstance inferInstance
    (pullbackTotalSpaceTopology Source j tSource)
    (pullbackTotalSpaceTopology Target j tTarget)
    inferInstance inferInstance inverse formula targetClass supported
    A A' D D' addA moduleA addA' moduleA' addD moduleD addD' moduleD'
    tNativeSource tNativeTarget e pOriginal piOriginal qOriginal qiOriginal
    evenCondition oddCondition action comparison matrixRule

private theorem HasNativeReciprocalSupportClass.cutoff
    {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M] [IsManifold (𝓡 dimension) ∞ M]
    [T2Space M] [CompactSpace M]
    [LocallyCompactSpace (CotangentTotalSpace (n := dimension) (M := M))]
    [T2Space (CotangentTotalSpace (n := dimension) (M := M))]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (pOriginal : ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (piOriginal : ∀ z : M, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
    (qOriginal : ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (qiOriginal : ∀ z : M, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z)
    (pfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z)) (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z)) (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (gZ : SmoothCotangentMetric (n := dimension) (M := M))
    (targetClass : CompactSupportKZero (CotangentTotalSpace (n := dimension) (M := M)))
    (originalSupport : HasNativeReciprocalSupportClass
      pOriginal piOriginal qOriginal qiOriginal targetClass)
    (hpOriginal : ∀ z ξ u v, (c₁ z).inner (pOriginal z ξ u) v = (c₀ z).inner u (piOriginal z ξ v))
    (hqOriginal : ∀ z ξ u v, (d₁ z).inner (qOriginal z ξ u) v = (d₀ z).inner u (qiOriginal z ξ v))
    (εPath RPath : ℝ) (hεPath : 0 < εPath) (hεPathOne : εPath ≤ 1)
    (hPathNative : ∀ (ε : ℝ), 0 < ε → ε ≤ εPath → ∀ (s : unitInterval)
      (z : M) (ξ : CotangentFiber (n := dimension) z), RPath ≤ gZ.length z ξ →
      ∀ (pi : A' z →ₗ[ℂ] A z) (qi : D' z →ₗ[ℂ] D z),
        (∀ u v, (c₁ z).inner
          (((1 - (s : ℂ)) • pOriginal z ξ + (s : ℂ) • pfFamily ε z ξ) u) v =
            (c₀ z).inner u (pi v)) →
        (∀ u v, (d₁ z).inner
          (((1 - (s : ℂ)) • qOriginal z ξ + (s : ℂ) • qfFamily ε z ξ) u) v =
            (d₀ z).inner u (qi v)) →
        Function.Bijective (reciprocalTensorSymbol
          ((1 - (s : ℂ)) • pOriginal z ξ + (s : ℂ) • pfFamily ε z ξ) pi
          ((1 - (s : ℂ)) • qOriginal z ξ + (s : ℂ) • qfFamily ε z ξ) qi)) :
    HasNativeReciprocalCutoffClass pfFamily qfFamily c₀ c₁ d₀ d₁ gZ targetClass := by
  refine ⟨εPath, hεPath, hεPathOne, ?_⟩
  intro Nplus Nminus
  let := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  intro sumSource sumTarget
  let eTensor := sumSource.linearEquiv
  let fTensor := sumTarget.linearEquiv
  obtain ⟨dNative, hdNativeClassUV, hdNativeTensor⟩ :=
    originalSupport Nplus Nminus sumSource sumTarget
  intro ε hεpos hεBound pi qi hpiFamily hqiFamily qK qKh hqKh
    Rtail hRtail hqKhTail hKtensorPair
  let symbolSupport := ellipticSymbolTriple qKh.val
    qKh.property.1.continuous hqKh
  have hSymbol (z : (symbolSupport.controlᶜ : Set (CotangentTotalSpace (n := dimension) (M := M))))
      (hξ : Rtail ≤ gZ.length z.val.proj z.val.snd) w :
      symbolSupport.boundary.linearEquiv z (eTensor z.val.proj w) =
        fTensor z.val.proj (reciprocalTensorSymbol (pfFamily ε z.val.proj z.val.snd)
          (pi z.val.proj z.val.snd) (qfFamily ε z.val.proj z.val.snd)
          (qi z.val.proj z.val.snd) w) := by
    have htail := hqKhTail z.val.proj z.val.snd hξ
    exact (ellipticSymbolTriple_boundary_apply qKh.val qKh.property.1.continuous hqKh z _).trans
      ((congrArg (fun L ↦ L (eTensor z.val.proj w)) htail).trans
        (hKtensorPair z.val.proj z.val.snd w))
  have hAffine (s : unitInterval) (z : CotangentTotalSpace (n := dimension) (M := M))
      (hξ : RPath ≤ gZ.length z.proj z.snd) :
      Function.Bijective (reciprocalTensorSymbol
        ((1 - (s : ℂ)) • pOriginal z.proj z.snd + (s : ℂ) • pfFamily ε z.proj z.snd)
        ((1 - (s : ℂ)) • piOriginal z.proj z.snd + (s : ℂ) • pi z.proj z.snd)
        ((1 - (s : ℂ)) • qOriginal z.proj z.snd + (s : ℂ) • qfFamily ε z.proj z.snd)
        ((1 - (s : ℂ)) • qiOriginal z.proj z.snd + (s : ℂ) • qi z.proj z.snd)) := by
    let P₀ := pOriginal z.proj z.snd
    let PI₀ := piOriginal z.proj z.snd
    let Q₀ := qOriginal z.proj z.snd
    let QI₀ := qiOriginal z.proj z.snd
    let P₁ := pfFamily ε z.proj z.snd
    let PI₁ := pi z.proj z.snd
    let Q₁ := qfFamily ε z.proj z.snd
    let QI₁ := qi z.proj z.snd
    let P := (1 - (s : ℂ)) • P₀ + (s : ℂ) • P₁
    let PI := (1 - (s : ℂ)) • PI₀ + (s : ℂ) • PI₁
    let Q := (1 - (s : ℂ)) • Q₀ + (s : ℂ) • Q₁
    let QI := (1 - (s : ℂ)) • QI₀ + (s : ℂ) • QI₁
    have hp (u : A z.proj) (v : A' z.proj) :
        (c₁ z.proj).inner (P u) v = (c₀ z.proj).inner u (PI v) := by
      simp only [P, PI, P₀, PI₀, P₁, PI₁, LinearMap.add_apply, LinearMap.smul_apply,
        (c₁ z.proj).add_left, (c₁ z.proj).smul_left,
        InnerProductSpace.Core.inner_add_right (c := (c₀ z.proj).toCore),
        InnerProductSpace.Core.inner_smul_right (c := (c₀ z.proj).toCore),
        map_sub, map_one, Complex.conj_ofReal, hpOriginal, hpiFamily]
    have hq (u : D z.proj) (v : D' z.proj) :
        (d₁ z.proj).inner (Q u) v = (d₀ z.proj).inner u (QI v) := by
      simp only [Q, QI, Q₀, QI₀, Q₁, QI₁, LinearMap.add_apply, LinearMap.smul_apply,
        (d₁ z.proj).add_left, (d₁ z.proj).smul_left,
        InnerProductSpace.Core.inner_add_right (c := (d₀ z.proj).toCore),
        InnerProductSpace.Core.inner_smul_right (c := (d₀ z.proj).toCore),
        map_sub, map_one, Complex.conj_ofReal, hqOriginal, hqiFamily]
    exact hPathNative ε hεpos hεBound s z.proj z.snd hξ PI QI hp hq
  have hclass := reciprocalSupportClass_eq_of_affine dNative symbolSupport
    (fun z ↦ eTensor z.proj) (fun z ↦ fTensor z.proj)
    (fun z ↦ pOriginal z.proj z.snd) (fun z ↦ pfFamily ε z.proj z.snd)
    (fun z ↦ piOriginal z.proj z.snd) (fun z ↦ pi z.proj z.snd)
    (fun z ↦ qOriginal z.proj z.snd) (fun z ↦ qfFamily ε z.proj z.snd)
    (fun z ↦ qiOriginal z.proj z.snd) (fun z ↦ qi z.proj z.snd)
    (fun z ↦ gZ.length z.proj z.snd) RPath Rtail gZ.isCompact_sublevel
    (fun z ↦ hdNativeTensor z.val z.property) hSymbol hAffine
  exact hclass.symm.trans hdNativeClassUV


omit [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F'] [T2Space Z] [CompactSpace Z]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
private theorem associatedOriginalVerticalSymbol_adjoint
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val) :
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let verticalOriginal :=
      (existsUnique_associatedSphereVerticalFullSymbol S σ σ' qfull.val hqfixed).choose
    let verticalReverse :=
      (existsUnique_associatedSphereVerticalFullSymbol S σ' σ
        (k.symbolSpaceAdjoint k' qfull).val
        (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)).choose
    ∀ (z : Z) (ξ : TangentSpace 𝓘(ℝ, En × Er) z →L[ℝ] ℝ) (s : D z) (t : D' z),
      (associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
        k'.toContinuousHermitianMetric z).inner (verticalOriginal z ξ s) t =
        (associatedEquivariantMetricCore S.toIsPrincipalBundle σ
          k.toContinuousHermitianMetric z).inner s (verticalReverse z ξ t) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro verticalOriginal verticalReverse z ξ s t
  let p₀ := (Quotient.out z).1
  let y := (Quotient.out z).2
  have hz : associatedBundleMk G P Sphere p₀ y = z := Quotient.out_eq z
  obtain ⟨s, rfl⟩ := (associatedEquivariantFiberMk_bijective
    S.toIsPrincipalBundle σ p₀ y hz).2 s
  obtain ⟨t, rfl⟩ := (associatedEquivariantFiberMk_bijective
    S.toIsPrincipalBundle σ' p₀ y hz).2 t
  have hforward :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ σ' qfull.val hqfixed).choose_spec.1
      p₀ y hz ξ s
  have hreverse :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ' σ
      (k.symbolSpaceAdjoint k' qfull).val
      (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)).choose_spec.1 p₀ y hz ξ t
  rw [hforward, hreverse]
  exact (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ'
    k'.toContinuousHermitianMetric hk' p₀ y hz _ t).trans
    (((k.pairing_symbolAdjoint k' qfull.val y
      (ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er) (associatedBundleMk G P Sphere p₀) y)) s t).symm).trans
      (associatedEquivariantMetricCore_inner S.toIsPrincipalBundle σ
        k.toContinuousHermitianMetric hk p₀ y hz s _).symm)

private def associatedNativeReciprocalClassForMaps
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let prB := cotangentProjection (n := n) (M := B)
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let NativeCot := TotalSpace ((En × Er) →L[ℝ] ℝ)
      (fun x : Z ↦ TangentSpace 𝓘(ℝ, En × Er) x →L[ℝ] ℝ)
    ∀ (_productClass : CompactSupportKZero NativeCot)
      (_pSupport : Hom (prB *ᵖ E) (prB *ᵖ E')) (_piSupport : Hom (prB *ᵖ E') (prB *ᵖ E))
      (_verticalOriginal : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D z →ₗ[ℂ] D' z)
      (_verticalReverse : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D' z →ₗ[ℂ] D z), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let prB := cotangentProjection (n := n) (M := B)
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let NativeCot := TotalSpace ((En × Er) →L[ℝ] ℝ)
    (fun x : Z ↦ TangentSpace 𝓘(ℝ, En × Er) x →L[ℝ] ℝ)
  dsimp only
  intro productClass pSupport piSupport verticalOriginal verticalReverse
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  letI := (cotangentLinearModelHomeomorph split.symm Z).symm.t2Space
  letI := (cotangentLinearModelHomeomorph split.symm Z).isOpenEmbedding.locallyCompactSpace
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let nativeTopologies := associatedSphereGradedNativeTensorTopologies S E E' F F' σ σ'
  letI : TopologicalSpace (TotalSpace Unit
    (fun z : Z ↦ (((πS : Z → B) *ᵖ E) z ⊗[ℂ] D z) ×
      (((πS : Z → B) *ᵖ E') z ⊗[ℂ] D' z))) := nativeTopologies.even
  letI : TopologicalSpace (TotalSpace Unit
    (fun z : Z ↦ (((πS : Z → B) *ᵖ E') z ⊗[ℂ] D z) ×
      (((πS : Z → B) *ᵖ E) z ⊗[ℂ] D' z))) := nativeTopologies.odd
  exact HasNativeReciprocalSupportClass (dimension := n + r) (M := Z)
      (A := (πS : Z → B) *ᵖ E) (A' := (πS : Z → B) *ᵖ E') (D := D) (D' := D')
      (fun z ξ ↦ pSupport.linearMap
        ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩)
      (fun z ξ ↦ piSupport.linearMap
        ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩)
      (fun z ξ ↦ verticalOriginal z (ξ.comp split.symm.toContinuousLinearMap))
      (fun z ξ ↦ verticalReverse z (ξ.comp split.symm.toContinuousLinearMap))
      (compactSupportKZeroPullback
        ⟨(cotangentLinearModelHomeomorph split.symm Z).symm,
          (cotangentLinearModelHomeomorph split.symm Z).symm.continuous⟩
        (cotangentLinearModelHomeomorph split.symm Z).symm.isProperMap
        productClass)

open scoped Classical in
private def HasAssociatedOriginalSupportClass
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    : Prop := by
  classical
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let u := homogeneousSymbolKClass 1 p hpi
  let v := equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe
  let productClass := associatedSphereTwistedProduct S u v
  let verticalOriginal :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ σ' qfull.val hqfixed).choose
  let verticalReverse :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ' σ
      (k.symbolSpaceAdjoint k' qfull).val
      (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)).choose
  exact associatedNativeReciprocalClassForMaps (a := a) (a' := a') (d := d) (e := e)
    (S := S) (E := E) (E' := E') (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ
    productClass (fullSymbolBundleHom pfull) (fullSymbolBundleHom (h.symbolSpaceAdjoint h' pfull))
    verticalOriginal verticalReverse


private theorem tensorPair_linearMap_ext_of_surjective
    {A₀ A₁ B₀ B₁ W V₀ V₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V₀] [AddCommGroup V₁]
    (j₀ : V₀ → B₀) (j₁ : V₁ → B₁) (hj₀ : Function.Surjective j₀)
    (hj₁ : Function.Surjective j₁)
    (L R : ((A₀ ⊗[ℂ] B₀) × (A₁ ⊗[ℂ] B₁)) →ₗ[ℂ] W)
    (h : ∀ u₀ u₁ v₀ v₁, L (u₀ ⊗ₜ[ℂ] j₀ v₀, u₁ ⊗ₜ[ℂ] j₁ v₁) =
      R (u₀ ⊗ₜ[ℂ] j₀ v₀, u₁ ⊗ₜ[ℂ] j₁ v₁)) : L = R := by
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro u v
    obtain ⟨v₀, rfl⟩ := hj₀ v
    simpa only [TensorProduct.zero_tmul, LinearMap.comp_apply, LinearMap.inl_apply] using h u 0 v₀ 0
  · apply TensorProduct.ext'
    intro u v
    obtain ⟨v₁, rfl⟩ := hj₁ v
    simpa only [TensorProduct.zero_tmul, LinearMap.comp_apply, LinearMap.inr_apply] using h 0 u 0 v₁

private theorem reciprocalTensorMatrix_eq_of_generatorAction
    {A B U V C D E F SphereEven SphereOdd : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup SphereEven] [AddCommGroup SphereOdd]
    (source : (A ⊗[ℂ] U) × (B ⊗[ℂ] V) →ₗ[ℂ] (C ⊗[ℂ] E) × (D ⊗[ℂ] F))
    (target : (B ⊗[ℂ] U) × (A ⊗[ℂ] V) →ₗ[ℂ] (D ⊗[ℂ] E) × (C ⊗[ℂ] F))
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (q : U →ₗ[ℂ] V) (q' : V →ₗ[ℂ] U)
    (nativeD : C →ₗ[ℂ] D) (nativeD' : D →ₗ[ℂ] C)
    (nativeQ : E →ₗ[ℂ] F) (nativeQ' : F →ₗ[ℂ] E)
    {sphereQ : SphereEven → SphereOdd} {sphereQ' : SphereOdd → SphereEven}
    {leftBase : A → C} {rightBase : B → D}
    {left : SphereEven → U} {right : SphereOdd → V}
    {nativeLeft : SphereEven → E} {nativeRight : SphereOdd → F}
    (hLeft : Function.Surjective left) (hRight : Function.Surjective right)
    (hAction : HasReciprocalTensorGeneratorAction source target d d' q q'
      nativeD nativeD' sphereQ sphereQ' leftBase rightBase left right nativeLeft nativeRight)
    (hQ : ∀ v, nativeQ (nativeLeft v) = nativeRight (sphereQ v))
    (hQ' : ∀ v, nativeQ' (nativeRight v) = nativeLeft (sphereQ' v)) :
    target.comp (reciprocalTensorSymbol d d' q q') =
      (reciprocalTensorSymbol nativeD nativeD' nativeQ nativeQ').comp source := by
  apply tensorPair_linearMap_ext_of_surjective left right hLeft hRight
  intro u₀ u₁ v₀ v₁
  have action := hAction u₀ u₁ v₀ v₁
  change target (reciprocalTensorSymbol d d' q q' (u₀ ⊗ₜ[ℂ] left v₀, u₁ ⊗ₜ[ℂ] right v₁)) =
    reciprocalTensorSymbol nativeD nativeD' nativeQ nativeQ'
      (source (u₀ ⊗ₜ[ℂ] left v₀, u₁ ⊗ₜ[ℂ] right v₁))
  rw [action.2, action.1]
  simp only [reciprocalTensorLiftedValue, reciprocalTensorSymbol, LinearMap.prod_apply,
    Function.prod, LinearMap.coprod_apply, LinearMap.neg_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, sub_eq_add_neg, hQ, hQ']

private def HasAssociatedOriginalSupportTransport
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let prY := cotangentProjection (n := r) (M := Sphere)
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := associatedBundle_t2Space («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  letI := associatedBundle_locallyCompactSpace («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  letI := associatedBundle_t2Space («Y» := SphereCot) S.toIsPrincipalBundle
  letI := associatedBundle_locallyCompactSpace («Y» := SphereCot) S.toIsPrincipalBundle
  let pSupport := fullSymbolBundleHom pfull
  let piSupport := fullSymbolBundleHom (h.symbolSpaceAdjoint h' pfull)
  let qSupport := fullSymbolBundleHom qfull
  let qiSupport := fullSymbolBundleHom (k.symbolSpaceAdjoint k' qfull)
  let hqSupportEquivariant := fullSymbolBundleHom_isEquivariant IG σ σ' qfull hqfixed
  let hqiSupportEquivariant := fullSymbolBundleHom_isEquivariant IG σ' σ
    (k.symbolSpaceAdjoint k' qfull)
    (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)
  let prB := cotangentProjection (n := n) (M := B)
  let σY := σ.pullback prY (fun _ _ ↦ rfl)
  let σY' := σ'.pullback prY (fun _ _ ↦ rfl)
  exact HasAssociatedActionSumTransport.{0, 0, _, _, _, _, _, _, _, _, _, _}
    («G» := G) (P := P) (B := B) («X» := BaseCot) («Y» := SphereCot) (projection := projection)
    (E₀ := prB *ᵖ E) (E₁ := prB *ᵖ E') (F₀ := prY *ᵖ F) (F₁ := prY *ᵖ F')
    prB (associatedSphereCotangentHomeomorph S ℋ) σY σY'
    pSupport piSupport qSupport qiSupport hqSupportEquivariant hqiSupportEquivariant
    (associatedSphereTwistedProduct S (homogeneousSymbolKClass 1 p hpi)
      (equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe))

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] [CompactSpace Z] [T2Space Z]
  [T2Space B] [CompactSpace B] [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F'] in
private def HasAssociatedOriginalSupportPairings
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    let prY := cotangentProjection (n := r) (M := Sphere)
    let pSupport := fullSymbolBundleHom pfull
    let piSupport := fullSymbolBundleHom (h.symbolSpaceAdjoint h' pfull)
    let qSupport := fullSymbolBundleHom qfull
    let qiSupport := fullSymbolBundleHom (k.symbolSpaceAdjoint k' qfull)
    let kSupport := k.toContinuousHermitianMetric.pullback prY
    let kSupport' := k'.toContinuousHermitianMetric.pullback prY
    (∀ (γ : G) (z : SphereCot) (s t : F z.proj),
      (kSupport.toCore (γ • z)).inner
        ((σ.pullback prY (fun _ _ ↦ rfl)).linearMap γ z s)
        ((σ.pullback prY (fun _ _ ↦ rfl)).linearMap γ z t) = (kSupport.toCore z).inner s t) ∧
    (∀ (γ : G) (z : SphereCot) (s t : F' z.proj),
      (kSupport'.toCore (γ • z)).inner
        ((σ'.pullback prY (fun _ _ ↦ rfl)).linearMap γ z s)
        ((σ'.pullback prY (fun _ _ ↦ rfl)).linearMap γ z t) = (kSupport'.toCore z).inner s t) ∧
    (∀ (z : BaseCot) (s : E z.proj) (t : E' z.proj),
      (h'.toCore z.proj).inner (pSupport.linearMap z s) t =
        (h.toCore z.proj).inner s (piSupport.linearMap z t)) ∧
    (∀ (z : SphereCot) (s : F z.proj) (t : F' z.proj),
      (kSupport'.toCore z).inner (qSupport.linearMap z s) t =
        (kSupport.toCore z).inner s (qiSupport.linearMap z t)) ∧
    qSupport.IsEquivariant (σ.pullback prY (fun _ _ ↦ rfl)) (σ'.pullback prY (fun _ _ ↦ rfl)) ∧
    qiSupport.IsEquivariant (σ'.pullback prY (fun _ _ ↦ rfl)) (σ.pullback prY (fun _ _ ↦ rfl))

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] [CompactSpace Z] [T2Space Z]
  [T2Space B] [CompactSpace B] [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F'] in
private theorem prepares_associatedOriginalSupportPairings
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val) :
    HasAssociatedOriginalSupportPairings (E := E) (E' := E') (σ := σ) (σ' := σ')
      h h' pfull k k' qfull := by
  unfold HasAssociatedOriginalSupportPairings
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  intro prY pSupport piSupport qSupport qiSupport kSupport kSupport'
  exact ⟨fun γ z s t ↦ hk γ z.proj s t, fun γ z s t ↦ hk' γ z.proj s t,
    fun z s t ↦ (h.pairing_symbolAdjoint h' pfull.val z.proj z.snd s t).symm,
    fun z s t ↦ (k.pairing_symbolAdjoint k' qfull.val z.proj z.snd s t).symm,
    fullSymbolBundleHom_isEquivariant IG σ σ' qfull hqfixed,
    fullSymbolBundleHom_isEquivariant IG σ' σ (k.symbolSpaceAdjoint k' qfull)
      (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)⟩

omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [T2Space Z] [CompactSpace Z] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem prepares_associatedOriginalSupportTransport_of_packets
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ)
    (pairings : HasAssociatedOriginalSupportPairings
      (E := E) (E' := E') (σ := σ) (σ' := σ') h h' pfull k k' qfull)
    (supportPackets : HasAssociatedSphereSupportPackets
      (E := E) (E' := E') (σ := σ) (σ' := σ')
      p hpi gB pfull hptail q hqi hqe g hlength qfull hqtail)
    : HasAssociatedOriginalSupportTransport (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed := by
  delta HasAssociatedOriginalSupportTransport
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  -- Keep the original class on the base while enlarging only its zero-section control.
  let prB := cotangentProjection (n := n) (M := B)
  let prY := cotangentProjection (n := r) (M := Sphere)
  let := isFiniteRank_pullback (E := E) prB
  let := isFiniteRank_pullback (E := E') prB
  let := isFiniteRank_pullback (E := F) prY
  let := isFiniteRank_pullback (E := F') prY
  -- These are the exact forward full symbols and adjoints for the original metrics.
  let pSupport := fullSymbolBundleHom pfull
  let piSupport := fullSymbolBundleHom (h.symbolSpaceAdjoint h' pfull)
  let qSupport := fullSymbolBundleHom qfull
  let qiSupport := fullSymbolBundleHom (k.symbolSpaceAdjoint k' qfull)
  let hSupport (z : BaseCot) := h.toCore z.proj
  let hSupport' (z : BaseCot) := h'.toCore z.proj
  let kSupport := k.toContinuousHermitianMetric.pullback prY
  let kSupport' := k'.toContinuousHermitianMetric.pullback prY
  exact exists_associatedSphereHermitianSumTransport_of_packets.{0, 0}
    (E₀ := prB *ᵖ E) (E₁ := prB *ᵖ E') S ℋ
    (F₀ := prY *ᵖ F) (F₁ := prY *ᵖ F')
    (σ.pullback prY (fun _ _ ↦ rfl)) (σ'.pullback prY (fun _ _ ↦ rfl))
    hSupport hSupport' kSupport kSupport' pSupport piSupport qSupport qiSupport
    pairings (homogeneousSymbolKClass 1 p hpi)
    (equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe)
    {z | gB.length z.proj z.snd ≤ 1} {z | g.length z.proj z.snd ≤ 1} supportPackets


omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [T2Space Z] [CompactSpace Z] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem prepares_associatedOriginalSupportTransport
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ)
    : HasAssociatedOriginalSupportTransport (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed := by
  exact prepares_associatedOriginalSupportTransport_of_packets
    (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ') ℋ
    p hpi gB h h' pfull hptail q hqi hqe g k k' hk hk' hlength qfull hqfixed hqtail
    (prepares_associatedOriginalSupportPairings
      (E := E) (E' := E') (σ := σ) (σ' := σ') h h' pfull k k' hk hk' qfull hqfixed)
    (prepares_associatedSphereSupportPackets
      (E := E) (E' := E') (σ := σ) (σ' := σ')
      p hpi gB pfull hptail q hqi hqe g hlength qfull hqtail)

private def HasAssociatedReciprocalModelTransport
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop := by
  classical
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let prB := cotangentProjection (n := n) (M := B)
  let prY := cotangentProjection (n := r) (M := Sphere)
  let σY := σ.pullback prY (fun _ _ ↦ rfl)
  let σY' := σ'.pullback prY (fun _ _ ↦ rfl)
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  letI := associatedBundle_t2Space («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection) prB)
  letI := associatedBundle_locallyCompactSpace («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection) prB)
  letI := associatedBundle_t2Space («Y» := SphereCot) S.toIsPrincipalBundle
  letI := associatedBundle_locallyCompactSpace («Y» := SphereCot) S.toIsPrincipalBundle
  let NativeCot := TotalSpace ((En × Er) →L[ℝ] ℝ)
    (fun x : Z ↦ TangentSpace 𝓘(ℝ, En × Er) x →L[ℝ] ℝ)
  let transportCondition (productClass : CompactSupportKZero NativeCot)
      (pSupport : Hom (prB *ᵖ E) (prB *ᵖ E')) (piSupport : Hom (prB *ᵖ E') (prB *ᵖ E))
      (qSupport : Hom (prY *ᵖ F) (prY *ᵖ F')) (qiSupport : Hom (prY *ᵖ F') (prY *ᵖ F))
      (hqSupportEquivariant : qSupport.IsEquivariant σY σY')
      (hqiSupportEquivariant : qiSupport.IsEquivariant σY' σY) :=
    HasAssociatedActionSumTransport.{0, 0, _, _, _, _, _, _, _, _, _, _}
      («G» := G) (P := P) (B := B) («X» := BaseCot) («Y» := SphereCot) (projection := projection)
      (E₀ := prB *ᵖ E) (E₁ := prB *ᵖ E') (F₀ := prY *ᵖ F) (F₁ := prY *ᵖ F')
      prB (associatedSphereCotangentHomeomorph S ℋ) σY σY'
      pSupport piSupport qSupport qiSupport hqSupportEquivariant hqiSupportEquivariant productClass
  refine ∀ (productClass : CompactSupportKZero NativeCot)
    (pSupport : Hom (prB *ᵖ E) (prB *ᵖ E')) (piSupport : Hom (prB *ᵖ E') (prB *ᵖ E))
    (qSupport : Hom (prY *ᵖ F) (prY *ᵖ F')) (qiSupport : Hom (prY *ᵖ F') (prY *ᵖ F))
    (hqSupportEquivariant : qSupport.IsEquivariant σY σY')
    (hqiSupportEquivariant : qiSupport.IsEquivariant σY' σY), ?_
  refine ∀ (transport : transportCondition productClass pSupport piSupport qSupport qiSupport
    hqSupportEquivariant hqiSupportEquivariant), ?_
  refine ∀ (gradedSupport : HasAssociatedSphereCotangentGradedTensorIso S E E' F F' ℋ σ σ')
    (verticalOriginal : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D z →ₗ[ℂ] D' z)
    (verticalReverse : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D' z →ₗ[ℂ] D z), ?_
  refine ∀ (hqValue : ∀ (p₀ : P) (y : Sphere) {z : Z}
      (hz : associatedBundleMk G P Sphere p₀ y = z) (ξ : (En × Er) →L[ℝ] ℝ) (w : F y),
      verticalOriginal z ξ (associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hz w) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hz
          (qSupport.linearMap ⟨y, ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
            (associatedBundleMk G P Sphere p₀) y)⟩ w))
    (hqiValue : ∀ (p₀ : P) (y : Sphere) {z : Z}
      (hz : associatedBundleMk G P Sphere p₀ y = z) (ξ : (En × Er) →L[ℝ] ℝ) (w : F' y),
      verticalReverse z ξ (associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hz w) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hz
          (qiSupport.linearMap ⟨y, ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
            (associatedBundleMk G P Sphere p₀) y)⟩ w)), ?_
  exact associatedNativeReciprocalClassForMaps (a := a) (a' := a') (d := d) (e := e)
    (S := S) (E := E) (E' := E') (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ
    productClass pSupport piSupport verticalOriginal verticalReverse

private def HasAssociatedReciprocalMatrixComparison
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) : Prop := by
  classical
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
  letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let prB := cotangentProjection (n := n) (M := B)
  let prY := cotangentProjection (n := r) (M := Sphere)
  let sphereTopology : TopologicalSpace SphereCot := inferInstance
  let sphereAction : MulAction G SphereCot := inferInstance
  let sphereContinuous : ContinuousSMul G SphereCot := inferInstance
  let baseTopology : TopologicalSpace BaseCot := inferInstance
  let topologyF := @pullbackBundleTopology SphereCot Sphere sphereTopology
    F (modelTopology (EuclideanSpace ℂ (Fin d)) F) prY
  let topologyF' := @pullbackBundleTopology SphereCot Sphere sphereTopology
    F' (modelTopology (EuclideanSpace ℂ (Fin e)) F') prY
  let addF (y : SphereCot) : AddCommGroup ((prY *ᵖ F) y) := inferInstance
  let modF (y : SphereCot) : Module ℂ ((prY *ᵖ F) y) := inferInstance
  let addF' (y : SphereCot) : AddCommGroup ((prY *ᵖ F') y) := inferInstance
  let modF' (y : SphereCot) : Module ℂ ((prY *ᵖ F') y) := inferInstance
  let rankF := @isFiniteRank_pullback SphereCot Sphere sphereTopology inferInstance
    F inferInstance inferInstance (modelTopology (EuclideanSpace ℂ (Fin d)) F) prY
      (isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F)
  let rankF' := @isFiniteRank_pullback SphereCot Sphere sphereTopology inferInstance
    F' inferInstance inferInstance (modelTopology (EuclideanSpace ℂ (Fin e)) F') prY
      (isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F')
  let σY := @EquivariantStructure.pullback G Sphere SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    sphereTopology sphereAction sphereContinuous F inferInstance inferInstance
    (modelTopology (EuclideanSpace ℂ (Fin d)) F) σ prY (fun _ _ ↦ rfl)
  let σY' := @EquivariantStructure.pullback G Sphere SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    sphereTopology sphereAction sphereContinuous F' inferInstance inferInstance
    (modelTopology (EuclideanSpace ℂ (Fin e)) F') σ' prY (fun _ _ ↦ rfl)
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  let DY := @AssociatedEquivariantFiber G P B SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
    (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY
  let DY' := @AssociatedEquivariantFiber G P B SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
    (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY'
  letI (z : AssociatedBundle G P SphereCot) : AddCommGroup (DY z) :=
    @associatedEquivariantFiberAddCommGroup G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY z
  letI (z : AssociatedBundle G P SphereCot) : Module ℂ (DY z) :=
    @associatedEquivariantFiberModule G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY z
  letI (z : AssociatedBundle G P SphereCot) : AddCommGroup (DY' z) :=
    @associatedEquivariantFiberAddCommGroup G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY' z
  letI (z : AssociatedBundle G P SphereCot) : Module ℂ (DY' z) :=
    @associatedEquivariantFiberModule G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY' z
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  refine ∀ (pSupport : Hom (prB *ᵖ E) (prB *ᵖ E')) (piSupport : Hom (prB *ᵖ E') (prB *ᵖ E))
    (qSupport : Hom (prY *ᵖ F) (prY *ᵖ F')) (qiSupport : Hom (prY *ᵖ F') (prY *ᵖ F))
    (hqSupportEquivariant : qSupport.IsEquivariant σY σY')
    (hqiSupportEquivariant : qiSupport.IsEquivariant σY' σY), ?_
  refine ∀ (verticalOriginal : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D z →ₗ[ℂ] D' z)
    (verticalReverse : ∀ z : Z, ((En × Er) →L[ℝ] ℝ) → D' z →ₗ[ℂ] D z), ?_
  refine ∀ (hqValue : ∀ (p₀ : P) (y : Sphere) {z : Z}
      (hz : associatedBundleMk G P Sphere p₀ y = z) (ξ : (En × Er) →L[ℝ] ℝ) (w : F y),
      verticalOriginal z ξ (associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hz w) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hz
          (qSupport.linearMap ⟨y, ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
            (associatedBundleMk G P Sphere p₀) y)⟩ w))
    (hqiValue : ∀ (p₀ : P) (y : Sphere) {z : Z}
      (hz : associatedBundleMk G P Sphere p₀ y = z) (ξ : (En × Er) →L[ℝ] ℝ) (w : F' y),
      verticalReverse z ξ (associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hz w) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hz
          (qiSupport.linearMap ⟨y, ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
            (associatedBundleMk G P Sphere p₀) y)⟩ w)), ?_
  let NativeCot := TotalSpace ((En × Er) →L[ℝ] ℝ)
    (fun x : Z ↦ TangentSpace 𝓘(ℝ, En × Er) x →L[ℝ] ℝ)
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let inverseSupport := (@associatedSphereCotangentHomeomorph n r P B
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    projection S ℋ).symm
  let pairedSupport := @associatedBundlePullbackProdMap G P B BaseCot SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance baseTopology
    inferInstance inferInstance projection S.toIsPrincipalBundle sphereTopology sphereAction prB
  let coordinate (z : NativeCot) := pairedSupport (inverseSupport z)
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let pOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) := pSupport.linearMap
    ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩
  let piOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) := piSupport.linearMap
    ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩
  let qOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalOriginal z (ξ.comp split.symm.toContinuousLinearMap)
  let qiOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalReverse z (ξ.comp split.symm.toContinuousLinearMap)
  let back (z : CotangentTotalSpace (n := n + r) (M := Z)) : NativeCot :=
    ⟨z.proj, z.snd.comp split.symm.toContinuousLinearMap⟩
  let qAssoc := @associatedEquivariantHom G P B SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
    (prY *ᵖ F) addF modF topologyF rankF
    (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY σY'
    qSupport hqSupportEquivariant
  let qiAssoc := @associatedEquivariantHom G P B SphereCot
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
    (prY *ᵖ F') addF' modF' topologyF' rankF'
    (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY' σY
    qiSupport hqiSupportEquivariant
  refine HasLinearActionComparison
    (HasAssociatedSphereReciprocalTensorAction S E E' F F' ℋ σ σ') back ?_ ?_
  · intro z
    let coord := coordinate (back z)
    exact reciprocalTensorSymbol (pSupport.linearMap coord.1) (piSupport.linearMap coord.1)
      (qAssoc.linearMap coord.2) (qiAssoc.linearMap coord.2)
  · intro z
    exact reciprocalTensorSymbol (pOriginal z.proj z.snd) (piOriginal z.proj z.snd)
      (qOriginal z.proj z.snd) (qiOriginal z.proj z.snd)

omit [IsSmoothComplexBundle (n := r) (r := d) F]
  [IsSmoothComplexBundle (n := r) (r := e) F'] [T2Space Z] [CompactSpace Z]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E] [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem associatedReciprocalMatrixComparison
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    HasAssociatedReciprocalMatrixComparison (a := a) (a' := a') (d := d) (e := e)
      (S := S) (E := E) (E' := E')
      (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ := by
  classical
  delta HasAssociatedReciprocalMatrixComparison HasLinearActionComparison
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro prB prY sphereTopology sphereAction sphereContinuous baseTopology topologyF topologyF'
    addF modF addF' modF' rankF rankF' σY σY' D D' DY DY'
  let (z : AssociatedBundle G P SphereCot) : AddCommGroup (DY z) :=
    @associatedEquivariantFiberAddCommGroup G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY z
  let (z : AssociatedBundle G P SphereCot) : Module ℂ (DY z) :=
    @associatedEquivariantFiberModule G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F) addF modF topologyF rankF S.toIsPrincipalBundle σY z
  let (z : AssociatedBundle G P SphereCot) : AddCommGroup (DY' z) :=
    @associatedEquivariantFiberAddCommGroup G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY' z
  let (z : AssociatedBundle G P SphereCot) : Module ℂ (DY' z) :=
    @associatedEquivariantFiberModule G P B SphereCot
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance projection sphereTopology sphereAction sphereContinuous
      (prY *ᵖ F') addF' modF' topologyF' rankF' S.toIsPrincipalBundle σY' z
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro pSupport piSupport qSupport qiSupport hqSupportEquivariant hqiSupportEquivariant
    verticalOriginal verticalReverse hqValue hqiValue NativeCot πS inverseSupport pairedSupport
    coordinate split pOriginal piOriginal qOriginal qiOriginal back qAssoc qiAssoc
    source target hgraded z w
  let back := back z
  let coord := coordinate back
  let sourceLinear := source back
  let targetLinear := target back
  let p₀ := (Quotient.out z.proj).1
  let y := (Quotient.out z.proj).2
  have hrep : associatedBundleMk G P Sphere p₀ y = z.proj := Quotient.out_eq z.proj
  let η : SphereCot := ⟨y, back.snd.comp
    (mfderiv (𝓡 r) 𝓘(ℝ, En × Er) (associatedBundleMk G P Sphere p₀) y)⟩
  let hη := (congrArg Prod.snd
    (associatedSphereCotangentHomeomorph_symm_paired_apply S ℋ back p₀ y hrep)).symm
  have hq (w : F y) :
      qOriginal z.proj z.snd
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hrep w) =
      associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hrep
        (qSupport.linearMap η w) := hqValue p₀ y hrep back.snd w
  have hqi (w : F' y) :
      qiOriginal z.proj z.snd
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σ' p₀ y hrep w) =
      associatedEquivariantFiberMk S.toIsPrincipalBundle σ p₀ y hrep
        (qiSupport.linearMap η w) := hqiValue p₀ y hrep back.snd w
  have generatorAction := hgraded pSupport piSupport qSupport qiSupport
    hqSupportEquivariant hqiSupportEquivariant back p₀ y hrep
  have hMatrix := reciprocalTensorMatrix_eq_of_generatorAction sourceLinear targetLinear
    (pSupport.linearMap coord.1) (piSupport.linearMap coord.1)
    (qAssoc.linearMap coord.2) (qiAssoc.linearMap coord.2)
    (pOriginal z.proj z.snd) (piOriginal z.proj z.snd)
    (qOriginal z.proj z.snd) (qiOriginal z.proj z.snd)
    (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σY p₀ η hη).2
    (associatedEquivariantFiberMk_bijective S.toIsPrincipalBundle σY' p₀ η hη).2
    generatorAction hq hqi
  exact LinearMap.congr_fun hMatrix w

omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E] [IsSmoothComplexBundle (n := n) (r := a') E']
  [CompactSpace Z] in
private theorem associatedReciprocalModelTransport_of_matrix
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (matrixComparison : HasAssociatedReciprocalMatrixComparison
      (a := a) (a' := a') (d := d) (e := e) (S := S) (E := E) (E' := E')
      (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ) :
    HasAssociatedReciprocalModelTransport (a := a) (a' := a') (d := d) (e := e)
      (S := S) (E := E) (E' := E')
      (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ := by
  classical
  delta HasAssociatedReciprocalModelTransport
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro prB prY σY σY' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro NativeCot transportCondition productClass pSupport piSupport qSupport qiSupport
    hqSupportEquivariant hqiSupportEquivariant transport gradedSupport
    verticalOriginal verticalReverse hqValue hqiValue
  have matrixRule := matrixComparison pSupport piSupport qSupport qiSupport
    hqSupportEquivariant hqiSupportEquivariant verticalOriginal verticalReverse hqValue hqiValue
  let homeomorph := associatedSphereCotangentHomeomorph S ℋ
  let := associatedBundle_t2Space («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection) prB)
  let := associatedBundle_locallyCompactSpace («Y» := SphereCot)
    (isPrincipalBundle_pullback («G» := G) (projection := projection) prB)
  let : TopologicalSpace (TotalSpace Unit (fun x : BaseCot ↦ E x.proj)) :=
    pullbackBundleTopology E prB
  let : TopologicalSpace (TotalSpace Unit (fun x : BaseCot ↦ E' x.proj)) :=
    pullbackBundleTopology E' prB
  have transportRule := @HasNativeReciprocalSupportClass.of_associated_model_transport
    (n + r) Z (En × Er) inferInstance inferInstance inferInstance inferInstance
    (associatedSphereIsManifold S) inferInstance
    (E₀ := fun x : BaseCot ↦ E x.proj) (E₁ := fun x : BaseCot ↦ E' x.proj)
    (addE₀ := fun x ↦ inferInstanceAs (AddCommGroup (E x.proj)))
    (modE₀ := fun x ↦ inferInstanceAs (Module ℂ (E x.proj)))
    (addE₁ := fun x ↦ inferInstanceAs (AddCommGroup (E' x.proj)))
    (modE₁ := fun x ↦ inferInstanceAs (Module ℂ (E' x.proj)))
    (F₀ := prY *ᵖ F) (F₁ := prY *ᵖ F')
    (f := prB) (coordinates := homeomorph) (action₀ := σY) (action₁ := σY')
    (p := pSupport) (pi := piSupport) (q := qSupport) (qi := qiSupport)
    (hqg := hqSupportEquivariant) (hqig := hqiSupportEquivariant) (targetClass := productClass)
    (transport := by
      dsimp only [transportCondition] at transport
      exact transport)
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let nativeTopologies := associatedSphereGradedNativeTensorTopologies S E E' F F' σ σ'
  let : TopologicalSpace (TotalSpace Unit
    (fun z : Z ↦ (((πS : Z → B) *ᵖ E) z ⊗[ℂ] D z) ×
      (((πS : Z → B) *ᵖ E') z ⊗[ℂ] D' z))) := nativeTopologies.even
  let : TopologicalSpace (TotalSpace Unit
    (fun z : Z ↦ (((πS : Z → B) *ᵖ E') z ⊗[ℂ] D z) ×
      (((πS : Z → B) *ᵖ E) z ⊗[ℂ] D' z))) := nativeTopologies.odd
  let pOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) := pSupport.linearMap
    ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩
  let piOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) := piSupport.linearMap
    ⟨πS z, ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))⟩
  let qOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalOriginal z (ξ.comp split.symm.toContinuousLinearMap)
  let qiOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalReverse z (ξ.comp split.symm.toContinuousLinearMap)
  let productTopologies := associatedSphereGradedProductTensorTopologies S E E' F F' σ σ'
  let rule := @transportRule productTopologies.even productTopologies.odd (by rfl) (by rfl)
  let nativeTransport := @rule
    (fun z : Z ↦ E (πS z)) (fun z : Z ↦ E' (πS z))
    (AssociatedEquivariantFiber S.toIsPrincipalBundle σ)
    (AssociatedEquivariantFiber S.toIsPrincipalBundle σ')
    (fun z ↦ inferInstanceAs (AddCommGroup (E (πS z))))
    (fun z ↦ inferInstanceAs (Module ℂ (E (πS z))))
    (fun z ↦ inferInstanceAs (AddCommGroup (E' (πS z))))
    (fun z ↦ inferInstanceAs (Module ℂ (E' (πS z))))
    (fun z ↦ associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z)
    (fun z ↦ associatedEquivariantFiberModule S.toIsPrincipalBundle σ z)
    (fun z ↦ associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z)
    (fun z ↦ associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z)
    nativeTopologies.even nativeTopologies.odd
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
    pOriginal piOriginal qOriginal qiOriginal
  unfold HasAssociatedSphereCotangentGradedTensorIso at gradedSupport
  have comparisonRule := nativeTransport _ _ _ gradedSupport
  unfold associatedNativeReciprocalClassForMaps
  refine comparisonRule ?_
  dsimp only [Bundle.Pullback, associatedSphereNativeCotangentProjection, cotangentProjection,
    ContinuousMap.coe_mk, ContinuousMap.fst, ContinuousMap.snd, LinearMap.comp_apply,
    pullbackAddCommGroup, instModulePullback, instAddCommMonoidPullback,
    pOriginal, piOriginal, qOriginal, qiOriginal, homeomorph, split, prB, prY,
    σY, σY', D, D', πS] at matrixRule ⊢
  with_reducible_and_instances exact matrixRule


omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E] [IsSmoothComplexBundle (n := n) (r := a') E']
  [CompactSpace Z] in
private theorem associatedReciprocalModelTransport
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    HasAssociatedReciprocalModelTransport (a := a) (a' := a') (d := d) (e := e)
      (S := S) (E := E) (E' := E')
      (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ := by
  exact associatedReciprocalModelTransport_of_matrix (a := a) (a' := a') (d := d) (e := e)
    (S := S) (E := E) (E' := E') (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ
    (associatedReciprocalMatrixComparison (a := a) (a' := a') (d := d) (e := e)
      (S := S) (E := E) (E' := E') (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ)


omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E] [IsSmoothComplexBundle (n := n) (r := a') E']
  [CompactSpace Z] in
private theorem exists_associatedOriginalSupportClass_of_transport
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (transportData : HasAssociatedOriginalSupportTransport (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed)
    (gradedSupport : letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
      letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
      HasAssociatedSphereCotangentGradedTensorIso S E E' F F' ℋ σ σ')
    : HasAssociatedOriginalSupportClass (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed := by
  delta HasAssociatedOriginalSupportClass
  delta HasAssociatedOriginalSupportTransport at transportData
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  have hqSupportEquivariant := fullSymbolBundleHom_isEquivariant IG σ σ' qfull hqfixed
  have hqReverseFixed := k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed
  have hqiSupportEquivariant := fullSymbolBundleHom_isEquivariant IG σ' σ
    (k.symbolSpaceAdjoint k' qfull) hqReverseFixed
  have forward := existsUnique_associatedSphereVerticalFullSymbol S σ σ' qfull.val hqfixed
  have reverse := existsUnique_associatedSphereVerticalFullSymbol S σ' σ
    (k.symbolSpaceAdjoint k' qfull).val hqReverseFixed
  exact associatedReciprocalModelTransport (a := a) (a' := a') (d := d) (e := e)
    (S := S) (E := E) (E' := E')
    (F := F) (F' := F') (σ := σ) (σ' := σ') ℋ
    (associatedSphereTwistedProduct S (homogeneousSymbolKClass 1 p hpi)
      (equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe))
    (fullSymbolBundleHom pfull) (fullSymbolBundleHom (h.symbolSpaceAdjoint h' pfull))
    (fullSymbolBundleHom qfull) (fullSymbolBundleHom (k.symbolSpaceAdjoint k' qfull))
    hqSupportEquivariant hqiSupportEquivariant transportData gradedSupport
    forward.choose reverse.choose forward.choose_spec.1 reverse.choose_spec.1

omit [IsSmoothComplexBundle (n := r) (r := d) F] [IsSmoothComplexBundle (n := r) (r := e) F']
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  [IsSmoothComplexBundle (n := n) (r := a') E'] [CompactSpace Z] in
private theorem exists_associatedOriginalSupportClass
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ)
    : HasAssociatedOriginalSupportClass (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed := by
  have transportData := prepares_associatedOriginalSupportTransport
    (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ') ℋ
    p hpi gB h h' pfull hptail q hqi hqe g k k' hk hk' hlength qfull hqfixed hqtail
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  exact exists_associatedOriginalSupportClass_of_transport
    (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ') ℋ
    p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed transportData
    (exists_associatedSphereCotangentGradedTensorIso S E E' F F' ℋ σ σ')

open scoped Classical in
private theorem associated_sphere_supported_class_of_original
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hCsum : ∑ i, (C.piece i).globalSymbol = pfull)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (r := d) (q := e) F F' 1 qfull.val)
    (originalSupport : HasAssociatedOriginalSupportClass (S := S) (E := E) (E' := E')
      (σ := σ) (σ' := σ') ℋ p hpi h h' pfull q hqi hqe k k' hk hk' qfull hqfixed)
    (verticalAdjoint : type_of% (associatedOriginalVerticalSymbol_adjoint
      (S := S) (σ := σ) (σ' := σ') k k' hk hk' qfull hqfixed)) :
    HasAssociatedSphereSupportedClass (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ')
      (ι := ι) C h h' k k' p hpi q hqi hqe qfull := by
  subst pfull
  let pfull := ∑ i, (C.piece i).globalSymbol
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  delta HasAssociatedSphereSupportedClass
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro u v productClass A A' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro hA hA' JH Rq b c hc θ hθK hθchart hθbase split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  let := (cotangentLinearModelHomeomorph split.symm Z).symm.t2Space
  let := (cotangentLinearModelHomeomorph split.symm Z).isOpenEmbedding.locallyCompactSpace
  intro πS Lq pfFamily AD AD' CPv qfFamily c₀ c₁ d₀ d₁ gZ hpartition
  let : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E)) :=
    Pullback.TotalSpace.topologicalSpace Unit E πS
  let : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E')) :=
    Pullback.TotalSpace.topologicalSpace Unit E' πS
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E (πS z) ⊗[ℂ] D z) × (E' (πS z) ⊗[ℂ] D' z))) :=
    sumTopology (E := fun z : Z ↦ E (πS z) ⊗[ℂ] D z)
      (F := fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)
  let : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E' (πS z) ⊗[ℂ] D z) × (E (πS z) ⊗[ℂ] D' z))) :=
    sumTopology (E := fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)
      (F := fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)
  -- Retain the complete affine path, using the same finite charts and original horizontal lift.
  have hGlobalPath := exists_associatedSphereNormalizedAffineInverse
    (n := n) (r := r) (d := d) (e := e) (ι := ι)
    S σ σ' E E' C hCell ℋ gB h h' qfull hqfixed hqfull g k k' hk hk'
    hA hA' JH Rq b c hc
    θ
    hθK
    hθchart
    hθbase
    gZ hpartition
  obtain ⟨εPath, RPath, hεPath, hεPathOne, hRPath, hPathAt⟩ := hGlobalPath
  let verticalOriginal :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ σ' qfull.val hqfixed).choose
  let verticalReverse :=
    (existsUnique_associatedSphereVerticalFullSymbol S σ' σ
      (k.symbolSpaceAdjoint k' qfull).val
      (k.symbolAdjoint_fixed IG σ σ' k' hk hk' qfull.val hqfixed)).choose
  let pOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    (pfull.val (πS z) (ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z)))).toLinearMap
  let piOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    ((h.symbolSpaceAdjoint h' pfull).val (πS z)
      (ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z)))).toLinearMap
  let qOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalOriginal z (ξ.comp split.symm.toContinuousLinearMap)
  let qiOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z) :=
    verticalReverse z (ξ.comp split.symm.toContinuousLinearMap)
  -- The original reverse factor is the specified metric adjoint before descending the quotient.
  have hpOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z)
      (s : E (πS z)) (t : E' (πS z)) :
      (c₁ z).inner (pOriginal z ξ s) t = (c₀ z).inner s (piOriginal z ξ t) :=
    (h.pairing_symbolAdjoint h' pfull.val (πS z)
      (ξ.comp (split.symm.toContinuousLinearMap.comp (ℋ.lift z))) s t).symm
  have hqOriginal (z : Z) (ξ : CotangentFiber (n := n + r) z)
      (s : D z) (t : D' z) :
      (d₁ z).inner (qOriginal z ξ s) t = (d₀ z).inner s (qiOriginal z ξ t) :=
    verticalAdjoint z (ξ.comp split.symm.toContinuousLinearMap) s t
  unfold HasAssociatedOriginalSupportClass at originalSupport
  unfold associatedNativeReciprocalClassForMaps at originalSupport
  exact HasNativeReciprocalSupportClass.cutoff pOriginal piOriginal qOriginal qiOriginal
    pfFamily qfFamily c₀ c₁ d₀ d₁ gZ _ originalSupport hpOriginal hqOriginal
    εPath RPath hεPath hεPathOne hPathAt


-- Normalize the native cutoff symbol and its original positive-parameter supported class.
open scoped Classical in
/-- Below a common positive-parameter threshold, a compatible native homogeneous cutoff symbol
has the original associated product class. -/
theorem associated_sphere_supported_class_call
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hCsum : ∑ i, (C.piece i).globalSymbol = pfull)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ)
    (hqfull : IsEllipticFullGlobalSymbol (r := d) (q := e) F F' 1 qfull.val) :
    HasAssociatedSphereSupportedClass (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ')
      (ι := ι) C h h' k k' p hpi q hqi hqe qfull := by
  have originalSupport := exists_associatedOriginalSupportClass
    (S := S) (E := E) (E' := E') (σ := σ) (σ' := σ') ℋ
    p hpi gB h h' pfull hptail q hqi hqe g k k' hk hk' hlength qfull hqfixed hqtail
  have verticalAdjoint := associatedOriginalVerticalSymbol_adjoint
    (S := S) (σ := σ) (σ' := σ') k k' hk hk' qfull hqfixed
  exact associated_sphere_supported_class_of_original (S := S) (E := E) (E' := E')
    (σ := σ) (σ' := σ') C hCell ℋ p hpi gB h h' pfull hCsum
    q hqi hqe g k k' hk hk' qfull hqfixed hqfull originalSupport verticalAdjoint

end AtiyahSinger
