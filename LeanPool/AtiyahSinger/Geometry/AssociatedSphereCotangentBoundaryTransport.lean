/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ReciprocalTensorTransport
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentTensorIso
public import LeanPool.AtiyahSinger.Topology.AssociatedEquivariantMaps

/-!
# The original associated cotangent coordinates and tensor boundary

Public module ID: M1070.

The paired image of the actual inverse cotangent realization has base covector
given by composition with the supplied horizontal lift. In every original
principal representative, its sphere covector is composition with the actual
fiber-inclusion derivative. These formulas connect the original associated
Hermitian product to the full tensor boundary on the native cotangent space.

All quotient, pullback and tensor topologies remain the original ones. No
native direct-sum model or compact-support class equality is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent verticalTangentTopology
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology isFiniteRank_associatedEquivariant
  tensorTopology isFiniteRank_tensor isFiniteRank_pullback sumTopology isFiniteRank_sum

/-- The induced pullback topology on a complex bundle with its specified total space. -/
abbrev pullbackBundleTopology {U V : Type*} [TopologicalSpace U]
    (E : V → Type*) [TopologicalSpace (TotalSpace Unit E)] (a : U → V) :
    TopologicalSpace (TotalSpace Unit (a *ᵖ E)) :=
  Pullback.TotalSpace.topologicalSpace Unit E a

/-- Internal pullback/sum reassociation, used at each original source and target sum. -/
private def pullbackSumIso {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (a : C(U, V)) (E F : V → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)] :
    Iso (a *ᵖ (E ×ᵇ F)) ((a *ᵖ E) ×ᵇ (a *ᵖ F)) where
  linearEquiv x := LinearEquiv.refl ℂ (E (a x) × F (a x))
  continuous_total := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · rw [(inducing_pullbackTotalSpaceEmbedding Unit E a).continuous_iff]
      exact (Pullback.continuous_proj Unit (E ×ᵇ F) a).prodMk
        (continuous_sum_fst.comp (Pullback.continuous_lift Unit (E ×ᵇ F) a))
    · rw [(inducing_pullbackTotalSpaceEmbedding Unit F a).continuous_iff]
      exact (Pullback.continuous_proj Unit (E ×ᵇ F) a).prodMk
        (continuous_sum_snd.comp (Pullback.continuous_lift Unit (E ×ᵇ F) a))
  continuous_symm := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit (E ×ᵇ F) a).continuous_iff]
    apply ((Pullback.continuous_proj Unit E a).comp continuous_sum_fst).prodMk
    apply continuous_induced_rng.mpr
    exact ((Pullback.continuous_lift Unit E a).comp continuous_sum_fst).prodMk
      ((Pullback.continuous_lift Unit F a).comp continuous_sum_snd)

private def IteratedPullbackBundleIso.gradedSum {Base Middle Domain Native : Type*}
    [TopologicalSpace Base] [TopologicalSpace Middle] [TopologicalSpace Domain]
    [TopologicalSpace Native] {j : C(Middle, Base)} {inv : C(Domain, Middle)}
    {p : C(Domain, Native)} {E F : Base → Type*} {A B : Native → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    {tE : TopologicalSpace (TotalSpace Unit E)} {tF : TopologicalSpace (TotalSpace Unit F)}
    {tA : TopologicalSpace (TotalSpace Unit A)} {tB : TopologicalSpace (TotalSpace Unit B)}
    (a : IteratedPullbackBundleIso E A j inv p tE tA)
    (b : IteratedPullbackBundleIso F B j inv p tF tB) :
    IteratedPullbackBundleIso (E ×ᵇ F) (A ×ᵇ B) j inv p
      (@sumTopology Base E tE F tF) (@sumTopology Native A tA B tB) := by
  letI := tE
  letI := tF
  letI := tA
  letI := tB
  exact ⟨((pullbackSumIso j E F).pullback inv).trans <|
    (pullbackSumIso inv (j *ᵖ E) (j *ᵖ F)).trans <|
      (a.toIso.sum b.toIso).trans (pullbackSumIso p A B).symm⟩

private theorem IteratedPullbackBundleIso.gradedSum_apply {Base Middle Domain Native : Type*}
    [TopologicalSpace Base] [TopologicalSpace Middle] [TopologicalSpace Domain]
    [TopologicalSpace Native] {j : C(Middle, Base)} {inv : C(Domain, Middle)}
    {p : C(Domain, Native)} {E F : Base → Type*} {A B : Native → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    {tE : TopologicalSpace (TotalSpace Unit E)} {tF : TopologicalSpace (TotalSpace Unit F)}
    {tA : TopologicalSpace (TotalSpace Unit A)} {tB : TopologicalSpace (TotalSpace Unit B)}
    (a : IteratedPullbackBundleIso E A j inv p tE tA)
    (b : IteratedPullbackBundleIso F B j inv p tF tB)
    (z : Domain) (v : E (j (inv z)) × F (j (inv z))) :
    (a.gradedSum b).toIso.linearEquiv z v =
      (a.toIso.linearEquiv z v.1, b.toIso.linearEquiv z v.2) :=
  rfl

variable {n r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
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
local notation "Q" => PrincipalBundlePullback f projection
local notation "W" => AssociatedBundle G Q Y
local notation "CotFiber" => fun z : Z ↦ TangentSpace 𝓘(ℝ, En × Er) z →L[ℝ] ℝ
local notation "NativeCot" => TotalSpace ((En × Er) →L[ℝ] ℝ) CotFiber

/-- The bundle projection from the native associated cotangent total space. -/
def associatedSphereNativeCotangentProjection :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    C(NativeCot, Z) := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  exact ⟨TotalSpace.proj, FiberBundle.continuous_proj ((En × Er) →L[ℝ] ℝ) CotFiber⟩

-- The two original cotangent factors retain the exact inclusion derivative and splitting.
/-- The actual inverse cotangent realization retains both full original covector factors. -/
theorem associatedSphereCotangentHomeomorph_symm_paired_apply
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let e := associatedSphereCotangentHomeomorph S H
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let j := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    ∀ (z : NativeCot) (p : P) (y : OrthogonalSphere r),
      associatedBundleMk G P (OrthogonalSphere r) p y = z.proj →
      j (e.symm z) =
        ((⟨base z.proj, z.snd.comp (H.lift z.proj)⟩ : X),
          associatedBundleMk G P Y p
            ⟨y, z.snd.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
              (associatedBundleMk G P (OrthogonalSphere r) p) y)⟩) := by
  classical
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro e base j z p y hz
  rcases z with ⟨z, ξ⟩
  change associatedBundleMk G P (OrthogonalSphere r) p y = z at hz
  subst z
  let z := associatedBundleMk G P (OrthogonalSphere r) p y
  let q := smoothAssociatedSphereProjection S
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let split := H.cotangentSplitHomeomorph q hq
  let ξB := ξ.comp (H.lift z)
  let η : Y := ⟨y, ξ.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
    (associatedBundleMk G P (OrthogonalSphere r) p) y)⟩
  let p₀ : Q := ⟨((⟨projection p, ξB⟩ : X), p), rfl⟩
  let w := associatedBundleMk G Q Y p₀ η
  -- The actual sphere derivative and its inverse identify the entire vertical covector.
  have hvertical : (associatedSphereCotangentRepresentative S p η).snd =
      verticalCotangentRestriction q z ξ := by
    apply ContinuousLinearMap.ext
    intro v
    let d := associatedSphereFiberTangentEquiv S p y
    change ξ (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
      (associatedBundleMk G P (OrthogonalSphere r) p) y (d.symm v)) = ξ v.val
    apply congrArg ξ
    have hd := (exists_associatedSphereFiberTangentEquiv S p y).choose_spec (d.symm v)
    change (d (d.symm v)).val = _ at hd
    exact hd.symm.trans (congrArg Subtype.val (d.apply_symm_apply v))
  -- The original quotient representative has exactly the same image under the chosen splitting.
  have hew : e w = (⟨z, ξ⟩ : NativeCot) := by
    apply split.injective
    have he := (exists_associatedSphereCotangentHomeomorph S H).choose_spec p₀ η
    change e w = split.symm _ at he
    rw [he, split.apply_symm_apply]
    have hs := (SmoothHorizontalLift.exists_cotangentSplitHomeomorph q hq H).choose_spec.1
      (⟨z, ξ⟩ : NativeCot)
    change split (⟨z, ξ⟩ : NativeCot) = _ at hs
    rw [hs]
    exact congrArg (fun v ↦ (⟨z, ξB, v⟩ :
      TotalSpace ((En →L[ℝ] ℝ) × (VerticalTangentModel (En × Er) En →L[ℝ] ℝ))
        (((q : Z → B) *ᵖ (fun b : B ↦ TangentSpace (𝓡 n) b →L[ℝ] ℝ)) ×ᵇ
          VerticalCotangentFiber (q : Z → B)))) hvertical
  -- Apply the actual inverse and then the unchanged paired quotient map.
  have hinverse : e.symm (⟨z, ξ⟩ : NativeCot) = w := by
    rw [← hew, e.symm_apply_apply]
  change j (e.symm (⟨z, ξ⟩ : NativeCot)) = _
  rw [hinverse]
  rfl


variable (E₀ : B → Type*) [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
  [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
  (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
  (F₀ F₁ : OrthogonalSphere r → Type)
  [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
  [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
  [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
  [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]

/-- The chosen native cotangent corner retains both original pullback topologies. -/
def associatedSphereNativeCotangentTensorCornerComparison
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :=
  (exists_associatedSphereCotangentTensorIso S H E₀ F₀ σ).choose_spec.choose_spec.choose

/-- The selected tensor isomorphism of one corner with its original pullback topologies. -/
def associatedSphereCotangentTensorCorner
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :=
  (associatedSphereNativeCotangentTensorCornerComparison S E₀ F₀ H σ).toIso

/-- The selected corner comparison as a linear equivalence on the original tensor fibers. -/
def associatedSphereCotangentTensorCornerFiberEquiv
    (σ : EquivariantStructure G F₀) (Domain : Type*) [TopologicalSpace Domain]
    (inverse : letI := S.toIsPrincipalBundle
      C(Domain, W)) (proj : C(Domain, Z))
    (hCorner : AssociatedSphereCotangentTensorIsoSpec S E₀ F₀ σ Domain inverse proj) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
    let DY := AssociatedEquivariantFiber S.toIsPrincipalBundle (σ.pullback pY (fun _ _ ↦ rfl))
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let j := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    ∀ z : Domain,
      (E₀ (f (j (inverse z)).1) ⊗[ℂ] DY (j (inverse z)).2) ≃ₗ[ℂ]
        E₀ (base (proj z)) ⊗[ℂ] D (proj z) := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  intro pY DY D base j z
  delta AssociatedSphereCotangentTensorIsoSpec at hCorner
  let comparison := hCorner.choose_spec.choose_spec.choose
  let e := @IteratedPullbackBundleIso.fiberEquiv Domain _ _ Z _ _ _ _ _ _
    _ _ _ _ _ inverse proj _ _ comparison
  exact e z

/-- The tensor corner acts on the original pair of algebraic fiber factors. -/
def associatedSphereCotangentTensorCornerFiberMap
    (σ : EquivariantStructure G F₀) (Domain : Type*) [TopologicalSpace Domain]
    (inverse : letI := S.toIsPrincipalBundle
      C(Domain, W)) (proj : C(Domain, Z))
    (hCorner : AssociatedSphereCotangentTensorIsoSpec S E₀ F₀ σ Domain inverse proj) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
    let DY := AssociatedEquivariantFiber S.toIsPrincipalBundle (σ.pullback pY (fun _ _ ↦ rfl))
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let j := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    ∀ z : Domain,
      (E₀ (f (j (inverse z)).1) ⊗[ℂ] DY (j (inverse z)).2) →
        E₀ (base (proj z)) ⊗[ℂ] D (proj z) := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  intro pY DY D base j z
  exact (associatedSphereCotangentTensorCornerFiberEquiv S E₀ F₀ σ Domain inverse proj
    hCorner z).toFun

private def associatedSphereNativeCotangentTensorCornerFiberEquiv
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :=
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let e := associatedSphereCotangentHomeomorph S H
  let inverse : C(NativeCot, W) := ⟨e.symm, e.symm.continuous⟩
  associatedSphereCotangentTensorCornerFiberEquiv S E₀ F₀ σ NativeCot inverse
    (associatedSphereNativeCotangentProjection S)
    (exists_associatedSphereCotangentTensorIso S H E₀ F₀ σ)

/-- The selected corner isomorphism evaluated in the native cotangent fibers. -/
def associatedSphereNativeCotangentTensorCornerFiberMap
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :=
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let e := associatedSphereCotangentHomeomorph S H
  let inverse : C(NativeCot, W) := ⟨e.symm, e.symm.continuous⟩
  associatedSphereCotangentTensorCornerFiberMap S E₀ F₀ σ NativeCot inverse
    (associatedSphereNativeCotangentProjection S)
    (exists_associatedSphereCotangentTensorIso S H E₀ F₀ σ)

private theorem associatedSphereNativeCotangentTensorCornerComparison_apply
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    ∀ z v, (associatedSphereNativeCotangentTensorCornerComparison S E₀ F₀ H σ).fiberEquiv z v =
      associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₀ H σ z v := by
  intro z v
  rfl

/-- The bundle map acts componentwise through the two specified fiber maps. -/
def HasProductFiberAction {Base : Type*} {E F U V : Base → Type*}
    (map : ∀ z, E z × F z → U z × V z) (left : ∀ z, E z → U z)
    (right : ∀ z, F z → V z) : Prop :=
  ∀ z v, (map z v).1 = left z v.1 ∧ (map z v).2 = right z v.2

/-- The reciprocal symbol in the two specified lifted fiber frames. -/
def reciprocalTensorLiftedValue {A B E F U V : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (d : A → B) (d' : B → A) (q : U → V) (q' : V → U)
    (left : U → E) (right : V → F) (a : A) (b : B) (u : U) (v : V) :
    (B ⊗[ℂ] E) × (A ⊗[ℂ] F) :=
  (d a ⊗ₜ[ℂ] left u - b ⊗ₜ[ℂ] left (q' v),
    a ⊗ₜ[ℂ] right (q u) + d' b ⊗ₜ[ℂ] right v)

/-- The two fiber maps intertwine the reciprocal action on the specified pure generators. -/
def HasReciprocalTensorGeneratorAction {A B U V C D E F SphereEven SphereOdd : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (aS : (A ⊗[ℂ] U) × (B ⊗[ℂ] V) → (C ⊗[ℂ] E) × (D ⊗[ℂ] F))
    (aT : (B ⊗[ℂ] U) × (A ⊗[ℂ] V) → (D ⊗[ℂ] E) × (C ⊗[ℂ] F))
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (q : U →ₗ[ℂ] V) (q' : V →ₗ[ℂ] U)
    (nativeD : C → D) (nativeD' : D → C)
    (nativeQ : SphereEven → SphereOdd) (nativeQ' : SphereOdd → SphereEven)
    (leftBase : A → C) (rightBase : B → D)
    (left : SphereEven → U) (right : SphereOdd → V)
    (nativeLeft : SphereEven → E) (nativeRight : SphereOdd → F) : Prop :=
  ∀ u₀ u₁ v₀ v₁,
    let w := (u₀ ⊗ₜ[ℂ] left v₀, u₁ ⊗ₜ[ℂ] right v₁)
    aS w = (leftBase u₀ ⊗ₜ[ℂ] nativeLeft v₀, rightBase u₁ ⊗ₜ[ℂ] nativeRight v₁) ∧
      aT (reciprocalTensorSymbol d d' q q' w) =
        reciprocalTensorLiftedValue nativeD nativeD' nativeQ nativeQ' nativeLeft nativeRight
          (leftBase u₀) (rightBase u₁) v₀ v₁

private theorem reciprocalTensorGeneratorAction_of_fiberMaps
    {A B U V C D E F SphereEven SphereOdd : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (evenLeft : A ⊗[ℂ] U ≃ₗ[ℂ] C ⊗[ℂ] E) (evenRight : B ⊗[ℂ] V ≃ₗ[ℂ] D ⊗[ℂ] F)
    (oddLeft : B ⊗[ℂ] U ≃ₗ[ℂ] D ⊗[ℂ] E) (oddRight : A ⊗[ℂ] V ≃ₗ[ℂ] C ⊗[ℂ] F)
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (q : U →ₗ[ℂ] V) (q' : V →ₗ[ℂ] U)
    (nativeD : C → D) (nativeD' : D → C)
    (nativeQ : SphereEven → SphereOdd) (nativeQ' : SphereOdd → SphereEven)
    (leftBase : A → C) (rightBase : B → D)
    (left : SphereEven → U) (right : SphereOdd → V)
    (nativeLeft : SphereEven → E) (nativeRight : SphereOdd → F)
    (hevenLeft : ∀ a v, evenLeft (a ⊗ₜ[ℂ] left v) = leftBase a ⊗ₜ[ℂ] nativeLeft v)
    (hevenRight : ∀ b v, evenRight (b ⊗ₜ[ℂ] right v) = rightBase b ⊗ₜ[ℂ] nativeRight v)
    (hoddLeft : ∀ b v, oddLeft (b ⊗ₜ[ℂ] left v) = rightBase b ⊗ₜ[ℂ] nativeLeft v)
    (hoddRight : ∀ a v, oddRight (a ⊗ₜ[ℂ] right v) = leftBase a ⊗ₜ[ℂ] nativeRight v)
    (hd : ∀ a, rightBase (d a) = nativeD (leftBase a))
    (hd' : ∀ b, leftBase (d' b) = nativeD' (rightBase b))
    (hq : ∀ v, q (left v) = right (nativeQ v))
    (hq' : ∀ v, q' (right v) = left (nativeQ' v)) :
    HasReciprocalTensorGeneratorAction (evenLeft.prodCongr evenRight) (oddLeft.prodCongr oddRight)
      d d' q q' nativeD nativeD' nativeQ nativeQ' leftBase rightBase left right
      nativeLeft nativeRight := by
  intro a b u v
  refine ⟨Prod.ext (hevenLeft a u) (hevenRight b v), ?_⟩
  simp only [reciprocalTensorSymbol, reciprocalTensorLiftedValue, LinearMap.prod_apply,
    Function.prod, LinearMap.coprod_apply, LinearMap.neg_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.prodCongr_apply, map_add, map_neg, sub_eq_add_neg, hq, hq',
    hoddLeft, hoddRight, hd, hd']

/-- The native even and odd fiber maps identify the specified reciprocal tensor symbol. -/
def HasAssociatedSphereReciprocalTensorAction
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :=
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
    let σY₀ := σ₀.pullback pY (fun _ _ ↦ rfl)
    let σY₁ := σ₁.pullback pY (fun _ _ ↦ rfl)
    let D₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀
    let D₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁
    let DY₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀
    let DY₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁
    letI (z : Z) : AddCommGroup (D₀ z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ₀ z
    letI (z : Z) : Module ℂ (D₀ z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ₀ z
    letI (z : Z) : AddCommGroup (D₁ z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ₁ z
    letI (z : Z) : Module ℂ (D₁ z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ₁ z
    letI (z : AssociatedBundle G P Y) : AddCommGroup (DY₀ z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₀ z
    letI (z : AssociatedBundle G P Y) : Module ℂ (DY₀ z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σY₀ z
    letI (z : AssociatedBundle G P Y) : AddCommGroup (DY₁ z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₁ z
    letI (z : AssociatedBundle G P Y) : Module ℂ (DY₁ z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σY₁ z
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let e := associatedSphereCotangentHomeomorph S H
    let inverse := e.symm
    let j := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    let P₀₀ (z : X × AssociatedBundle G P Y) := E₀ (f z.1) ⊗[ℂ] DY₀ z.2
    let P₁₁ (z : X × AssociatedBundle G P Y) := E₁ (f z.1) ⊗[ℂ] DY₁ z.2
    let P₁₀ (z : X × AssociatedBundle G P Y) := E₁ (f z.1) ⊗[ℂ] DY₀ z.2
    let P₀₁ (z : X × AssociatedBundle G P Y) := E₀ (f z.1) ⊗[ℂ] DY₁ z.2
    let T₀₀ (z : Z) := E₀ (base z) ⊗[ℂ] D₀ z
    let T₁₁ (z : Z) := E₁ (base z) ⊗[ℂ] D₁ z
    let T₁₀ (z : Z) := E₁ (base z) ⊗[ℂ] D₀ z
    let T₀₁ (z : Z) := E₀ (base z) ⊗[ℂ] D₁ z
    fun (aS : ∀ z : NativeCot, P₀₀ (j (inverse z)) × P₁₁ (j (inverse z)) →
        T₀₀ z.proj × T₁₁ z.proj)
      (aT : ∀ z : NativeCot, P₁₀ (j (inverse z)) × P₀₁ (j (inverse z)) →
        T₁₀ z.proj × T₀₁ z.proj) ↦
    ∀ (d : Hom (f *ᵖ E₀) (f *ᵖ E₁)) (d' : Hom (f *ᵖ E₁) (f *ᵖ E₀))
      (q : Hom (pY *ᵖ F₀) (pY *ᵖ F₁)) (q' : Hom (pY *ᵖ F₁) (pY *ᵖ F₀))
      (hq : q.IsEquivariant σY₀ σY₁) (hq' : q'.IsEquivariant σY₁ σY₀)
      (z : NativeCot) (p : P) (y : OrthogonalSphere r)
      (hz : associatedBundleMk G P (OrthogonalSphere r) p y = z.proj),
      let η : Y := ⟨y, z.snd.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
        (associatedBundleMk G P (OrthogonalSphere r) p) y)⟩
      let paired := associatedSphereCotangentHomeomorph_symm_paired_apply S H z p y hz
      let hη := (congrArg Prod.snd paired).symm
      let hbase : f (j (inverse z)).1 = base z.proj :=
        congrArg (fun w : X × AssociatedBundle G P Y ↦ f w.1) paired
      let ξ : X := ⟨base z.proj, z.snd.comp (H.lift z.proj)⟩
      HasReciprocalTensorGeneratorAction (aS z) (aT z)
        (d.linearMap (j (inverse z)).1) (d'.linearMap (j (inverse z)).1)
        ((associatedEquivariantHom S.toIsPrincipalBundle σY₀ σY₁ q hq).linearMap
          (j (inverse z)).2)
        ((associatedEquivariantHom S.toIsPrincipalBundle σY₁ σY₀ q' hq').linearMap
          (j (inverse z)).2)
        (fun u ↦ d.linearMap ξ u) (fun u ↦ d'.linearMap ξ u)
        (fun v ↦ q.linearMap η v) (fun v ↦ q'.linearMap η v)
        (cast (congrArg E₀ hbase)) (cast (congrArg E₁ hbase))
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σY₀ p η hη)
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σY₁ p η hη)
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σ₀ p y hz)
        (associatedEquivariantFiberMk S.toIsPrincipalBundle σ₁ p y hz)


/-- The even and odd comparisons satisfy both component conditions and the joint action. -/
def HasGradedFiberComparison {Base : Type*}
    {EvenSource EvenTarget OddSource OddTarget : Base → Type*}
    [∀ z, AddCommGroup (EvenSource z)] [∀ z, Module ℂ (EvenSource z)]
    [∀ z, AddCommGroup (EvenTarget z)] [∀ z, Module ℂ (EvenTarget z)]
    [∀ z, AddCommGroup (OddSource z)] [∀ z, Module ℂ (OddSource z)]
    [∀ z, AddCommGroup (OddTarget z)] [∀ z, Module ℂ (OddTarget z)]
    [tEvenSource : TopologicalSpace (TotalSpace Unit EvenSource)]
    [tEvenTarget : TopologicalSpace (TotalSpace Unit EvenTarget)]
    [tOddSource : TopologicalSpace (TotalSpace Unit OddSource)]
    [tOddTarget : TopologicalSpace (TotalSpace Unit OddTarget)]
    (evenCondition : (∀ z, EvenSource z → EvenTarget z) → Prop)
    (oddCondition : (∀ z, OddSource z → OddTarget z) → Prop)
    (action : (∀ z, EvenSource z → EvenTarget z) →
      (∀ z, OddSource z → OddTarget z) → Prop) : Prop :=
  ∃ aS : Iso EvenSource EvenTarget,
    ∃ aT : Iso OddSource OddTarget,
      evenCondition (fun z w ↦ aS.linearEquiv z w) ∧
      oddCondition (fun z w ↦ aT.linearEquiv z w) ∧
      action (fun z w ↦ aS.linearEquiv z w) (fun z w ↦ aT.linearEquiv z w)

/-- The graded comparison with the prescribed iterated and single pullback topologies. -/
def HasGradedPullbackComparison {Domain Middle Product Native : Type*}
    [TopologicalSpace Domain] [TopologicalSpace Middle]
    [TopologicalSpace Product] [TopologicalSpace Native]
    {Source Target : Product → Type*} {NativeSource NativeTarget : Native → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [∀ z, AddCommGroup (NativeSource z)] [∀ z, Module ℂ (NativeSource z)]
    [∀ z, AddCommGroup (NativeTarget z)] [∀ z, Module ℂ (NativeTarget z)]
    (j : C(Middle, Product)) (inverse : C(Domain, Middle)) (proj : C(Domain, Native))
    (tSource : TopologicalSpace (TotalSpace Unit Source))
    (tTarget : TopologicalSpace (TotalSpace Unit Target))
    (tNativeSource : TopologicalSpace (TotalSpace Unit NativeSource))
    (tNativeTarget : TopologicalSpace (TotalSpace Unit NativeTarget))
    (evenCondition : (∀ z, (inverse *ᵖ (j *ᵖ Source)) z → (proj *ᵖ NativeSource) z) → Prop)
    (oddCondition : (∀ z, (inverse *ᵖ (j *ᵖ Target)) z → (proj *ᵖ NativeTarget) z) → Prop)
    (action : (∀ z, (inverse *ᵖ (j *ᵖ Source)) z → (proj *ᵖ NativeSource) z) →
      (∀ z, (inverse *ᵖ (j *ᵖ Target)) z → (proj *ᵖ NativeTarget) z) → Prop) : Prop :=
  HasGradedFiberComparison
    (tEvenSource := iteratedPullbackTotalSpaceTopology Source j inverse tSource)
    (tOddSource := iteratedPullbackTotalSpaceTopology Target j inverse tTarget)
    (tEvenTarget := pullbackTotalSpaceTopology NativeSource proj tNativeSource)
    (tOddTarget := pullbackTotalSpaceTopology NativeTarget proj tNativeTarget)
    evenCondition oddCondition action

/-- The four tensor-corner topologies before taking the even and odd sums. -/
structure GradedTensorCornerTopologies {Base : Type*}
    (EvenLeft EvenRight OddLeft OddRight : Base → Type*) where
  /-- The first even corner. -/
  evenLeft : TopologicalSpace (TotalSpace Unit EvenLeft)
  /-- The second even corner. -/
  evenRight : TopologicalSpace (TotalSpace Unit EvenRight)
  /-- The first odd corner. -/
  oddLeft : TopologicalSpace (TotalSpace Unit OddLeft)
  /-- The second odd corner. -/
  oddRight : TopologicalSpace (TotalSpace Unit OddRight)

/-- The direct sum topology on the two even corners. -/
abbrev GradedTensorCornerTopologies.even {Base : Type*}
    {A B C D : Base → Type*} (t : GradedTensorCornerTopologies A B C D) :
    TopologicalSpace (TotalSpace Unit (A ×ᵇ B)) :=
  @sumTopology Base A t.evenLeft B t.evenRight

/-- The direct sum topology on the two odd corners. -/
abbrev GradedTensorCornerTopologies.odd {Base : Type*}
    {A B C D : Base → Type*} (t : GradedTensorCornerTopologies A B C D) :
    TopologicalSpace (TotalSpace Unit (C ×ᵇ D)) :=
  @sumTopology Base C t.oddLeft D t.oddRight

/-- The four total-space topologies of an ordered graded tensor product. -/
def gradedTensorTopologies {Base : Type*} [tBase : TopologicalSpace Base]
    (E₀ E₁ F₀ F₁ : Base → Type*)
    [∀ z, AddCommGroup (E₀ z)] [∀ z, Module ℂ (E₀ z)]
    [∀ z, AddCommGroup (E₁ z)] [∀ z, Module ℂ (E₁ z)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    (tE₀ : TopologicalSpace (TotalSpace Unit E₀))
    (tE₁ : TopologicalSpace (TotalSpace Unit E₁))
    (tF₀ : TopologicalSpace (TotalSpace Unit F₀))
    (tF₁ : TopologicalSpace (TotalSpace Unit F₁)) :
    GradedTensorCornerTopologies
      (fun z ↦ E₀ z ⊗[ℂ] F₀ z) (fun z ↦ E₁ z ⊗[ℂ] F₁ z)
      (fun z ↦ E₁ z ⊗[ℂ] F₀ z) (fun z ↦ E₀ z ⊗[ℂ] F₁ z) :=
  ⟨@tensorTopology Base tBase E₀ _ _ tE₀ F₀ _ _ tF₀,
    @tensorTopology Base tBase E₁ _ _ tE₁ F₁ _ _ tF₁,
    @tensorTopology Base tBase E₁ _ _ tE₁ F₀ _ _ tF₀,
    @tensorTopology Base tBase E₀ _ _ tE₀ F₁ _ _ tF₁⟩

/-- The two original total-space topologies pulled back along the same map. -/
def pullbackPairTopologies {Domain Base : Type*} [TopologicalSpace Domain]
    (E F : Base → Type*) [TopologicalSpace (TotalSpace Unit E)]
    [TopologicalSpace (TotalSpace Unit F)] (project : Domain → Base) :
    TopologicalSpace (TotalSpace Unit (project *ᵖ E)) ×
      TopologicalSpace (TotalSpace Unit (project *ᵖ F)) :=
  ⟨pullbackBundleTopology E project, pullbackBundleTopology F project⟩

/-- Even and odd total-space topologies over the paired sphere and base cotangent spaces. -/
def associatedSphereGradedProductTensorTopologies
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :=
  letI := S.toIsPrincipalBundle
  let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
  let σY₀ := σ₀.pullback pY (fun _ _ ↦ rfl)
  let σY₁ := σ₁.pullback pY (fun _ _ ↦ rfl)
  let DY₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀
  let DY₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁
  let tDY₀ := associatedEquivariantTotalTopology S.toIsPrincipalBundle σY₀
  let tDY₁ := associatedEquivariantTotalTopology S.toIsPrincipalBundle σY₁
  let First := X
  let Second := AssociatedBundle G P Y
  let A₀ (z : First × Second) := E₀ (f z.1)
  let A₁ (z : First × Second) := E₁ (f z.1)
  let B₀ (z : First × Second) := DY₀ z.2
  let B₁ (z : First × Second) := DY₁ z.2
  letI (z : First × Second) : AddCommGroup (B₀ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₀ z.2
  letI (z : First × Second) : Module ℂ (B₀ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₀ z.2
  letI (z : First × Second) : AddCommGroup (B₁ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₁ z.2
  letI (z : First × Second) : Module ℂ (B₁ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₁ z.2
  let firstBaseTopologies := pullbackPairTopologies E₀ E₁ f
  let firstTopologies := @pullbackPairTopologies (First × Second) First _ (f *ᵖ E₀) (f *ᵖ E₁)
    firstBaseTopologies.1 firstBaseTopologies.2 Prod.fst
  let secondTopologies := @pullbackPairTopologies (First × Second) Second _ DY₀ DY₁
    tDY₀ tDY₁ Prod.snd
  gradedTensorTopologies A₀ A₁ B₀ B₁
    firstTopologies.1 firstTopologies.2 secondTopologies.1 secondTopologies.2

/-- Even and odd total-space topologies over the associated sphere bundle. -/
def associatedSphereGradedNativeTensorTopologies
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :=
  letI := S.toIsPrincipalBundle
  let D₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀
  let D₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁
  let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
  let baseTopologies := pullbackPairTopologies E₀ E₁ base
  gradedTensorTopologies (base *ᵖ E₀) (base *ᵖ E₁) D₀ D₁
    baseTopologies.1 baseTopologies.2
    (associatedEquivariantTotalTopology S.toIsPrincipalBundle σ₀)
    (associatedEquivariantTotalTopology S.toIsPrincipalBundle σ₁)

/-- The original graded pullbacks agree with the exact native reciprocal symbol. -/
def HasAssociatedSphereCotangentGradedTensorIso
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) : Prop := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let action := HasAssociatedSphereReciprocalTensorAction S E₀ E₁ F₀ F₁ H σ₀ σ₁
  let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
  let σY₀ := σ₀.pullback pY (fun _ _ ↦ rfl)
  let σY₁ := σ₁.pullback pY (fun _ _ ↦ rfl)
  let D₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀
  let D₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁
  let DY₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀
  let DY₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁
  let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
  let e := associatedSphereCotangentHomeomorph S H
  let inverse : C(NativeCot, W) := ⟨e.symm, e.symm.continuous⟩
  let proj := associatedSphereNativeCotangentProjection S
  let j := associatedBundlePullbackProdMap
    («G» := G) («Y» := Y) (projection := projection) f
  let A₀ (z : X × AssociatedBundle G P Y) := E₀ (f z.1)
  let A₁ (z : X × AssociatedBundle G P Y) := E₁ (f z.1)
  let B₀ (z : X × AssociatedBundle G P Y) := DY₀ z.2
  let B₁ (z : X × AssociatedBundle G P Y) := DY₁ z.2
  letI (z : X × AssociatedBundle G P Y) : AddCommGroup (B₀ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₀ z.2
  letI (z : X × AssociatedBundle G P Y) : Module ℂ (B₀ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₀ z.2
  letI (z : X × AssociatedBundle G P Y) : AddCommGroup (B₁ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₁ z.2
  letI (z : X × AssociatedBundle G P Y) : Module ℂ (B₁ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₁ z.2
  let P₀₀ := fun z ↦ A₀ z ⊗[ℂ] B₀ z
  let P₁₁ := fun z ↦ A₁ z ⊗[ℂ] B₁ z
  let P₁₀ := fun z ↦ A₁ z ⊗[ℂ] B₀ z
  let P₀₁ := fun z ↦ A₀ z ⊗[ℂ] B₁ z
  let T₀₀ := fun z : Z ↦ E₀ (base z) ⊗[ℂ] D₀ z
  let T₁₁ := fun z : Z ↦ E₁ (base z) ⊗[ℂ] D₁ z
  let T₁₀ := fun z : Z ↦ E₁ (base z) ⊗[ℂ] D₀ z
  let T₀₁ := fun z : Z ↦ E₀ (base z) ⊗[ℂ] D₁ z
  let Source := P₀₀ ×ᵇ P₁₁
  let Target := P₁₀ ×ᵇ P₀₁
  let NativeSource := T₀₀ ×ᵇ T₁₁
  let NativeTarget := T₁₀ ×ᵇ T₀₁
  let productTopologies := associatedSphereGradedProductTensorTopologies S E₀ E₁ F₀ F₁ σ₀ σ₁
  let nativeTopologies := associatedSphereGradedNativeTensorTopologies S E₀ E₁ F₀ F₁ σ₀ σ₁
  let map₀₀ := associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₀ H σ₀
  let map₁₁ := associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₁ H σ₁
  let map₁₀ := associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₀ H σ₀
  let map₀₁ := associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₁ H σ₁
  let evenCondition (map : ∀ z : NativeCot, Source (j (inverse z)) →
      NativeSource (proj z)) :=
    HasProductFiberAction map map₀₀ map₁₁
  let oddCondition (map : ∀ z : NativeCot, Target (j (inverse z)) →
      NativeTarget (proj z)) :=
    HasProductFiberAction map map₁₀ map₀₁
  exact HasGradedPullbackComparison j inverse proj productTopologies.even productTopologies.odd
    nativeTopologies.even nativeTopologies.odd evenCondition oddCondition action

private theorem associatedSphereNativeCotangentTensorCornerFiberEquiv_tmul
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ : EquivariantStructure G F₀) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
    let σY := σ.pullback pY (fun _ _ ↦ rfl)
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let inverse := (associatedSphereCotangentHomeomorph S H).symm
    let j := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    ∀ (z : NativeCot) (p : P) (y : OrthogonalSphere r)
      (hz : associatedBundleMk G P (OrthogonalSphere r) p y = z.proj),
      let η : Y := ⟨y, z.snd.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
        (associatedBundleMk G P (OrthogonalSphere r) p) y)⟩
      let paired := associatedSphereCotangentHomeomorph_symm_paired_apply S H z p y hz
      let hη := (congrArg Prod.snd paired).symm
      let hbase : f (j (inverse z)).1 = base z.proj :=
        congrArg (fun w : X × AssociatedBundle G P Y ↦ f w.1) paired
      ∀ (u : E₀ (f (j (inverse z)).1)) (v : F₀ y),
        associatedSphereNativeCotangentTensorCornerFiberEquiv S E₀ F₀ H σ z
          (u ⊗ₜ[ℂ] associatedEquivariantFiberMk S.toIsPrincipalBundle σY p η hη v) =
        cast (congrArg E₀ hbase) u ⊗ₜ[ℂ]
          associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y hz v := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro pY σY base inverse j z p y hz η paired hη hbase u v
  exact (exists_associatedSphereCotangentTensorIso S H E₀ F₀ σ).choose_spec.choose_spec.choose_spec
    z p η hη u v

private theorem associatedSphere_nativeCotangentCornerAction
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    HasAssociatedSphereReciprocalTensorAction S E₀ E₁ F₀ F₁ H σ₀ σ₁
      (fun z w ↦ (associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₀ H σ₀ z w.1,
        associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₁ H σ₁ z w.2))
      (fun z w ↦ (associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₀ H σ₀ z w.1,
        associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₁ H σ₁ z w.2)) := by
  classical
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
  let σY₀ := σ₀.pullback pY (fun _ _ ↦ rfl)
  let σY₁ := σ₁.pullback pY (fun _ _ ↦ rfl)
  let (z : Z) : AddCommGroup (AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ₀ z
  let (z : Z) : Module ℂ (AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ₀ z
  let (z : Z) : AddCommGroup (AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ₁ z
  let (z : Z) : Module ℂ (AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ₁ z
  let (z : AssociatedBundle G P Y) :
      AddCommGroup (AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₀ z
  let (z : AssociatedBundle G P Y) :
      Module ℂ (AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₀ z
  let (z : AssociatedBundle G P Y) :
      AddCommGroup (AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₁ z
  let (z : AssociatedBundle G P Y) :
      Module ℂ (AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₁ z
  let inverse := (associatedSphereCotangentHomeomorph S H).symm
  let j := associatedBundlePullbackProdMap
    («G» := G) («Y» := Y) (projection := projection) f
  dsimp only [HasAssociatedSphereReciprocalTensorAction]
  intro d d' q q' hq hq' z p y hz
  let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
  let η : Y := ⟨y, z.snd.comp (mfderiv (𝓡 r) 𝓘(ℝ, En × Er)
    (associatedBundleMk G P (OrthogonalSphere r) p) y)⟩
  have paired := associatedSphereCotangentHomeomorph_symm_paired_apply S H z p y hz
  have hη := (congrArg Prod.snd paired).symm
  let ξ : X := ⟨base z.proj, z.snd.comp (H.lift z.proj)⟩
  have h₀₀ := associatedSphereNativeCotangentTensorCornerFiberEquiv_tmul S E₀ F₀ H σ₀ z p y hz
  have h₁₁ := associatedSphereNativeCotangentTensorCornerFiberEquiv_tmul S E₁ F₁ H σ₁ z p y hz
  have h₁₀ := associatedSphereNativeCotangentTensorCornerFiberEquiv_tmul S E₁ F₀ H σ₀ z p y hz
  have h₀₁ := associatedSphereNativeCotangentTensorCornerFiberEquiv_tmul S E₀ F₁ H σ₁ z p y hz
  have hx : (j (inverse z)).1 = ξ := congrArg Prod.fst paired
  -- Equality of the full base covectors transports both original horizontal maps.
  have hcast₀ (x x' : X) (h : x = x') (u : E₀ (f x)) :
      cast (congrArg E₁ (congrArg (fun t : X ↦ f t) h)) (d.linearMap x u) =
        d.linearMap x' (cast (congrArg E₀ (congrArg (fun t : X ↦ f t) h)) u) := by
    subst x'
    rfl
  have hcast₁ (x x' : X) (h : x = x') (u : E₁ (f x)) :
      cast (congrArg E₀ (congrArg (fun t : X ↦ f t) h)) (d'.linearMap x u) =
        d'.linearMap x' (cast (congrArg E₁ (congrArg (fun t : X ↦ f t) h)) u) := by
    subst x'
    rfl
  refine reciprocalTensorGeneratorAction_of_fiberMaps
    (associatedSphereNativeCotangentTensorCornerFiberEquiv S E₀ F₀ H σ₀ z)
    (associatedSphereNativeCotangentTensorCornerFiberEquiv S E₁ F₁ H σ₁ z)
    (associatedSphereNativeCotangentTensorCornerFiberEquiv S E₁ F₀ H σ₀ z)
    (associatedSphereNativeCotangentTensorCornerFiberEquiv S E₀ F₁ H σ₁ z)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₀₀ h₁₁ h₁₀ h₀₁ (hcast₀ _ _ hx) (hcast₁ _ _ hx) ?_ ?_
  · intro v
    exact associatedEquivariantHom_apply S.toIsPrincipalBundle σY₀ σY₁ q hq p η hη v
  · intro v
    exact associatedEquivariantHom_apply S.toIsPrincipalBundle σY₁ σY₀ q' hq' p η hη v

private def HasPairPullbackComparison {Domain Middle Product Native : Type*}
    [TopologicalSpace Domain] [TopologicalSpace Middle]
    [TopologicalSpace Product] [TopologicalSpace Native]
    {Source : Product → Type*} {Target : Native → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    (j : C(Middle, Product)) (inverse : C(Domain, Middle)) (proj : C(Domain, Native))
    (tSource : TopologicalSpace (TotalSpace Unit Source))
    (tTarget : TopologicalSpace (TotalSpace Unit Target))
    (condition : (∀ z, (inverse *ᵖ (j *ᵖ Source)) z → (proj *ᵖ Target) z) → Prop) : Prop :=
  letI := iteratedPullbackTotalSpaceTopology Source j inverse tSource
  letI := pullbackTotalSpaceTopology Target proj tTarget
  ∃ e : Iso (inverse *ᵖ (j *ᵖ Source)) (proj *ᵖ Target),
    condition (fun z v ↦ e.linearEquiv z v)

private theorem HasPairPullbackComparison.of_corner_isos {Domain Middle Product Native : Type*}
    [TopologicalSpace Domain] [TopologicalSpace Middle]
    [TopologicalSpace Product] [TopologicalSpace Native]
    {E F : Product → Type*} {A B : Native → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    {j : C(Middle, Product)} {inverse : C(Domain, Middle)} {proj : C(Domain, Native)}
    {tE : TopologicalSpace (TotalSpace Unit E)} {tF : TopologicalSpace (TotalSpace Unit F)}
    {tA : TopologicalSpace (TotalSpace Unit A)} {tB : TopologicalSpace (TotalSpace Unit B)}
    (left : IteratedPullbackBundleIso E A j inverse proj tE tA)
    (right : IteratedPullbackBundleIso F B j inverse proj tF tB)
    (mapLeft : ∀ z, E (j (inverse z)) → A (proj z))
    (mapRight : ∀ z, F (j (inverse z)) → B (proj z))
    (hLeft : ∀ z v, left.toIso.linearEquiv z v = mapLeft z v)
    (hRight : ∀ z v, right.toIso.linearEquiv z v = mapRight z v) :
    HasPairPullbackComparison j inverse proj (@sumTopology Product E tE F tF)
      (@sumTopology Native A tA B tB) (fun m ↦ HasProductFiberAction m mapLeft mapRight) := by
  delta HasPairPullbackComparison
  refine ⟨(left.gradedSum right).toIso, fun z v ↦ ?_⟩
  have h := IteratedPullbackBundleIso.gradedSum_apply left right z v
  exact ⟨(congrArg Prod.fst h).trans (hLeft z v.1),
    (congrArg Prod.snd h).trans (hRight z v.2)⟩

private theorem HasGradedPullbackComparison.of_pairs {Domain Middle Product Native : Type*}
    [TopologicalSpace Domain] [TopologicalSpace Middle]
    [TopologicalSpace Product] [TopologicalSpace Native]
    {E₀ E₁ F₀ F₁ : Product → Type*} {A₀ A₁ B₀ B₁ : Native → Type*}
    [∀ z, AddCommGroup (E₀ z)] [∀ z, Module ℂ (E₀ z)]
    [∀ z, AddCommGroup (E₁ z)] [∀ z, Module ℂ (E₁ z)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [∀ z, AddCommGroup (A₀ z)] [∀ z, Module ℂ (A₀ z)]
    [∀ z, AddCommGroup (A₁ z)] [∀ z, Module ℂ (A₁ z)]
    [∀ z, AddCommGroup (B₀ z)] [∀ z, Module ℂ (B₀ z)]
    [∀ z, AddCommGroup (B₁ z)] [∀ z, Module ℂ (B₁ z)]
    {j : C(Middle, Product)} {inverse : C(Domain, Middle)} {proj : C(Domain, Native)}
    {tE : TopologicalSpace (TotalSpace Unit (E₀ ×ᵇ E₁))}
    {tF : TopologicalSpace (TotalSpace Unit (F₀ ×ᵇ F₁))}
    {tA : TopologicalSpace (TotalSpace Unit (A₀ ×ᵇ A₁))}
    {tB : TopologicalSpace (TotalSpace Unit (B₀ ×ᵇ B₁))}
    (e₀ : ∀ z, E₀ (j (inverse z)) → A₀ (proj z))
    (e₁ : ∀ z, E₁ (j (inverse z)) → A₁ (proj z))
    (f₀ : ∀ z, F₀ (j (inverse z)) → B₀ (proj z))
    (f₁ : ∀ z, F₁ (j (inverse z)) → B₁ (proj z))
    (even : HasPairPullbackComparison j inverse proj tE tA
      (fun m ↦ HasProductFiberAction m e₀ e₁))
    (odd : HasPairPullbackComparison j inverse proj tF tB
      (fun m ↦ HasProductFiberAction m f₀ f₁))
    (action : (∀ z, E₀ (j (inverse z)) × E₁ (j (inverse z)) → A₀ (proj z) × A₁ (proj z)) →
      (∀ z, F₀ (j (inverse z)) × F₁ (j (inverse z)) → B₀ (proj z) × B₁ (proj z)) → Prop)
    (hAction : action (fun z v ↦ (e₀ z v.1, e₁ z v.2)) (fun z v ↦ (f₀ z v.1, f₁ z v.2))) :
    HasGradedPullbackComparison j inverse proj tE tF tA tB
      (fun m ↦ HasProductFiberAction m e₀ e₁) (fun m ↦ HasProductFiberAction m f₀ f₁) action := by
  delta HasPairPullbackComparison at even odd
  delta HasGradedPullbackComparison HasGradedFiberComparison
  let := iteratedPullbackTotalSpaceTopology (E₀ ×ᵇ E₁) j inverse tE
  let := iteratedPullbackTotalSpaceTopology (F₀ ×ᵇ F₁) j inverse tF
  let := pullbackTotalSpaceTopology (A₀ ×ᵇ A₁) proj tA
  let := pullbackTotalSpaceTopology (B₀ ×ᵇ B₁) proj tB
  obtain ⟨evenIso, he⟩ := even
  obtain ⟨oddIso, hf⟩ := odd
  refine ⟨evenIso, oddIso, he, hf, ?_⟩
  have heq : (fun z v ↦ evenIso.linearEquiv z v) = (fun z v ↦ (e₀ z v.1, e₁ z v.2)) :=
    funext fun z ↦ funext fun v ↦ Prod.ext (he z v).1 (he z v).2
  have hfeq : (fun z v ↦ oddIso.linearEquiv z v) = (fun z v ↦ (f₀ z v.1, f₁ z v.2)) :=
    funext fun z ↦ funext fun v ↦ Prod.ext (hf z v).1 (hf z v).2
  exact (congrArg₂ action heq hfeq).mpr hAction

private def HasAssociatedSphereCotangentTensorPair
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) : Prop := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
  let σY₀ := σ₀.pullback pY (fun _ _ ↦ rfl)
  let σY₁ := σ₁.pullback pY (fun _ _ ↦ rfl)
  let D₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₀
  let D₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σ₁
  let DY₀ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₀
  let DY₁ := AssociatedEquivariantFiber S.toIsPrincipalBundle σY₁
  let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
  let e := associatedSphereCotangentHomeomorph S H
  let inverse : C(NativeCot, W) := ⟨e.symm, e.symm.continuous⟩
  let proj := associatedSphereNativeCotangentProjection S
  let j := associatedBundlePullbackProdMap
    («G» := G) («Y» := Y) (projection := projection) f
  let A₀ (z : X × AssociatedBundle G P Y) := E₀ (f z.1)
  let A₁ (z : X × AssociatedBundle G P Y) := E₁ (f z.1)
  let B₀ (z : X × AssociatedBundle G P Y) := DY₀ z.2
  let B₁ (z : X × AssociatedBundle G P Y) := DY₁ z.2
  letI (z : X × AssociatedBundle G P Y) : AddCommGroup (B₀ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₀ z.2
  letI (z : X × AssociatedBundle G P Y) : Module ℂ (B₀ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₀ z.2
  letI (z : X × AssociatedBundle G P Y) : AddCommGroup (B₁ z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY₁ z.2
  letI (z : X × AssociatedBundle G P Y) : Module ℂ (B₁ z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σY₁ z.2
  let P₀₀ := fun z ↦ A₀ z ⊗[ℂ] B₀ z
  let P₁₁ := fun z ↦ A₁ z ⊗[ℂ] B₁ z
  let T₀₀ := fun z : Z ↦ E₀ (base z) ⊗[ℂ] D₀ z
  let T₁₁ := fun z : Z ↦ E₁ (base z) ⊗[ℂ] D₁ z
  let Source := P₀₀ ×ᵇ P₁₁
  let NativeSource := T₀₀ ×ᵇ T₁₁
  let productTopologies := associatedSphereGradedProductTensorTopologies S E₀ E₁ F₀ F₁ σ₀ σ₁
  let nativeTopologies := associatedSphereGradedNativeTensorTopologies S E₀ E₁ F₀ F₁ σ₀ σ₁
  let left := associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₀ H σ₀
  let right := associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₁ H σ₁
  let condition (map : ∀ z : NativeCot, Source (j (inverse z)) → NativeSource (proj z)) :=
    HasProductFiberAction map left right
  exact HasPairPullbackComparison j inverse proj productTopologies.even nativeTopologies.even
    condition

private theorem exists_associatedSphereCotangentTensorPair
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :
    HasAssociatedSphereCotangentTensorPair S E₀ E₁ F₀ F₁ H σ₀ σ₁ := by
  let left := associatedSphereNativeCotangentTensorCornerComparison S E₀ F₀ H σ₀
  let right := associatedSphereNativeCotangentTensorCornerComparison S E₁ F₁ H σ₁
  have hleft := associatedSphereNativeCotangentTensorCornerComparison_apply S E₀ F₀ H σ₀
  have hright := associatedSphereNativeCotangentTensorCornerComparison_apply S E₁ F₁ H σ₁
  exact HasPairPullbackComparison.of_corner_isos left right
    (associatedSphereNativeCotangentTensorCornerFiberMap S E₀ F₀ H σ₀)
    (associatedSphereNativeCotangentTensorCornerFiberMap S E₁ F₁ H σ₁) hleft hright

-- Four original tensor comparisons retain their native dependent pullback topologies.
/-- The original graded tensor isomorphisms retain the exact reciprocal boundary action. -/
theorem exists_associatedSphereCotangentGradedTensorIso
    (H : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (σ₀ : EquivariantStructure G F₀) (σ₁ : EquivariantStructure G F₁) :
    HasAssociatedSphereCotangentGradedTensorIso S E₀ E₁ F₀ F₁ H σ₀ σ₁ := by
  have even := exists_associatedSphereCotangentTensorPair S E₀ E₁ F₀ F₁ H σ₀ σ₁
  have odd := exists_associatedSphereCotangentTensorPair S E₁ E₀ F₀ F₁ H σ₀ σ₁
  have hAction := associatedSphere_nativeCotangentCornerAction S E₀ E₁ F₀ F₁ H σ₀ σ₁
  delta HasAssociatedSphereCotangentGradedTensorIso
  apply HasGradedPullbackComparison.of_pairs
  · exact even
  · exact odd
  · exact hAction

end AtiyahSinger
