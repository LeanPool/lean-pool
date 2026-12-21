/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentSplitting
public import LeanPool.AtiyahSinger.Topology.AssociatedSupportProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedTwistedProduct

/-!
# Tensor bundles under the original associated-sphere cotangent realization

Public module ID: M1073.

The inverse of the specified cotangent homeomorphism pulls the original paired
product bundle to the cotangent pullback of the original associated tensor
bundle. The base vector and the sphere vector retain the same principal
representative. The only casts are along the proved identities of the actual
base maps. No compact-support class or symbol identity is assumed.

This is the bundle comparison needed for the full Hermitian representative in
SG III.13. It uses the native full-product cotangent model, and the original
Unit pullback, associated quotient and finite-rank tensor topologies.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent verticalTangentTopology
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology isFiniteRank_associatedEquivariant
  tensorTopology isFiniteRank_tensor isFiniteRank_pullback

/-- The original total-space topology pulled back along the specified continuous map. -/
abbrev pullbackTotalSpaceTopology {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Y → Type*) (p : C(X, Y)) (topology : TopologicalSpace (TotalSpace Unit E)) :
    TopologicalSpace (TotalSpace Unit (p *ᵖ E)) :=
  @Pullback.TotalSpace.topologicalSpace Y Unit E X p _ topology

/-- The original total-space topology under two successive pullbacks. -/
abbrev iteratedPullbackTotalSpaceTopology {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (E : Z → Type*) (j : C(Y, Z)) (k : C(X, Y))
    (t : TopologicalSpace (TotalSpace Unit E)) :
    TopologicalSpace (TotalSpace Unit (k *ᵖ (j *ᵖ E))) :=
  pullbackTotalSpaceTopology (j *ᵖ E) k (pullbackTotalSpaceTopology E j t)

/-- Bundle isomorphisms from an iterated pullback to a single pullback over the same base. -/
structure IteratedPullbackBundleIso {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (E : Z → Type*) (F : W → Type*)
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ w, AddCommGroup (F w)] [∀ w, Module ℂ (F w)]
    (j : C(Y, Z)) (k : C(X, Y)) (p : C(X, W))
    (tE : TopologicalSpace (TotalSpace Unit E)) (tF : TopologicalSpace (TotalSpace Unit F)) :
    Type _ where
  /-- The bundle isomorphism with the specified pullback topologies. -/
  toIso : @Iso X (k *ᵖ (j *ᵖ E)) (p *ᵖ F) _ _ _ _
    (iteratedPullbackTotalSpaceTopology E j k tE) (pullbackTotalSpaceTopology F p tF)

/-- The fiberwise equivalences of the specified iterated pullback comparison. -/
def IteratedPullbackBundleIso.fiberEquiv {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {E : Z → Type*} {F : W → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ w, AddCommGroup (F w)] [∀ w, Module ℂ (F w)]
    {j : C(Y, Z)} {k : C(X, Y)} {p : C(X, W)}
    {tE : TopologicalSpace (TotalSpace Unit E)} {tF : TopologicalSpace (TotalSpace Unit F)}
    (a : IteratedPullbackBundleIso E F j k p tE tF) := a.toIso.linearEquiv

/-- Two native base maps agree at each point. -/
def FiberMapsAgree {X Y : Type*} (f g : X → Y) : Prop :=
  ∀ x, f x = g x

/-- A pullback comparison that identifies the prescribed vectors on each quotient representative. -/
def ExistsIteratedPullbackRepresentativeIso {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (E : Z → Type*) (F : W → Type*)
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ w, AddCommGroup (F w)] [∀ w, Module ℂ (F w)]
    (j : C(Y, Z)) (k : C(X, Y)) (p : C(X, W))
    (tE : TopologicalSpace (TotalSpace Unit E)) (tF : TopologicalSpace (TotalSpace Unit F))
    {P Representative QuotientSpace : Type*} (U : X → Type*) (V : Representative → Type*)
    (mk : P → Representative → QuotientSpace) (coord : X → QuotientSpace)
    (source : ∀ x p y, mk p y = coord x → U x → V y → E (j (k x)))
    (target : ∀ x q y, mk q y = coord x → U x → V y → F (p x)) : Prop :=
  ∃ a : IteratedPullbackBundleIso E F j k p tE tF,
    ∀ x q y h u v, a.toIso.linearEquiv x (source x q y h u v) = target x q y h u v

private theorem exists_pullbackIso_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Y → Type*) [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [TopologicalSpace (TotalSpace Unit E)] (a b : C(X, Y)) (hab : a = b) :
    ∃ t : Iso (a *ᵖ E) (b *ᵖ E), ∀ x v,
      t.linearEquiv x v = cast (congrArg E (congrArg (fun g : C(X, Y) ↦ g x) hab)) v := by
  subst b
  exact ⟨Iso.refl _, fun _ _ ↦ rfl⟩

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

private theorem compose_fiber_isomorphisms_value {Base : Type*} {A B C D E : Base → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)] [TopologicalSpace (TotalSpace Unit B)]
    [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)] [TopologicalSpace (TotalSpace Unit C)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)] [TopologicalSpace (TotalSpace Unit D)]
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    (i : Iso A B) (j : Iso B C) (k : Iso C D) (l : Iso D E) (z : Base)
    (a : A z) (b : B z) (c : C z) (d : D z) (e : E z)
    (hi : i.linearEquiv z a = b) (hj : j.linearEquiv z b = c)
    (hk : k.linearEquiv z c = d) (hl : l.linearEquiv z d = e) :
    (i.trans (j.trans (k.trans l))).linearEquiv z a = e :=
  (congrArg (l.linearEquiv z) ((congrArg (k.linearEquiv z)
    ((congrArg (j.linearEquiv z) hi).trans hj)).trans hk)).trans hl

/-- Representative compatibility for the two original cotangent tensor carriers. -/
def AssociatedSphereCotangentTensorIsoSpec
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    (F : OrthogonalSphere r → Type) [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (σ : EquivariantStructure G F)
    (Domain : Type*) [TopologicalSpace Domain]
    (inverse : let := S.toIsPrincipalBundle; C(Domain, W)) (proj : C(Domain, Z)) : Prop :=
    let := S.toIsPrincipalBundle
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let Native := Domain
    let SphereAssociated := AssociatedBundle G P Y
    let ProductBase := X × SphereAssociated
    let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
    let baseFiber : X → Type _ := fun x ↦ E (f x)
    let sphereFiber : Y → Type := F ∘ pY
    let σY := σ.pullback pY (fun _ _ ↦ rfl)
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let DY := AssociatedEquivariantFiber S.toIsPrincipalBundle σY
    let (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    let (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    let (z : SphereAssociated) : AddCommGroup (DY z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σY z
    let (z : SphereAssociated) : Module ℂ (DY z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σY z
    let base := associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
    let qY : C(SphereAssociated, Z) := associatedBundleMap (P := P) pY (fun _ _ ↦ rfl)
    let j : C(W, ProductBase) := associatedBundlePullbackProdMap
      («G» := G) («Y» := Y) (projection := projection) f
    let c : C(Native, ProductBase) := j.comp inverse
    let A := (ContinuousMap.fst : C(ProductBase, X)) *ᵖ (f *ᵖ E)
    let B₀ := (ContinuousMap.snd : C(ProductBase, SphereAssociated)) *ᵖ DY
    let Pair := fun z ↦ A z ⊗[ℂ] B₀ z
    let T := fun z : Z ↦ ((base : Z → B) *ᵖ E) z ⊗[ℂ] D z
    let pairTopology : TopologicalSpace (TotalSpace Unit Pair) := tensorTopology (E := A) (F := B₀)
    let tensorBundleTopology : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (base : Z → B) *ᵖ E) (F := D)
    let coordinates : Native → ProductBase := c
    let xCoord : Native → X := Prod.fst ∘ coordinates
    let yCoord : Native → SphereAssociated := Prod.snd ∘ coordinates
    let nativeTopology : TopologicalSpace Native := inferInstance
    let associatedTopology : TopologicalSpace W := inferInstance
    let productTopology : TopologicalSpace ProductBase := inferInstance
    let baseTopology : TopologicalSpace Z := inferInstance
    let pairAdd : ∀ z, AddCommGroup (Pair z) := fun _ ↦ inferInstance
    let pairModule : ∀ z, Module ℂ (Pair z) := fun _ ↦ inferInstance
    let targetAdd : ∀ z, AddCommGroup (T z) := fun _ ↦ inferInstance
    let targetModule : ∀ z, Module ℂ (T z) := fun _ ↦ inferInstance
    let comparison := @ExistsIteratedPullbackRepresentativeIso Native W
      ProductBase Z nativeTopology associatedTopology productTopology baseTopology
      Pair T pairAdd pairModule targetAdd targetModule
      j inverse proj pairTopology tensorBundleTopology
    let originalBase : Native → B := (f : X → B) ∘ xCoord
    let nativeBase : Native → B := (base : Z → B) ∘ (proj : Native → Z)
    let originalPoint : Native → Z := (qY : SphereAssociated → Z) ∘ yCoord
    let nativePoint : Native → Z := proj
    ∃ (hbase : FiberMapsAgree originalBase nativeBase)
      (hpoint : FiberMapsAgree originalPoint nativePoint),
      comparison (P := P) (Representative := Y) (QuotientSpace := SphereAssociated)
        (baseFiber ∘ xCoord) sphereFiber
        (associatedBundleMk G P Y) yCoord
        (fun z p η hz u v ↦ TensorProduct.tmul ℂ u
          (associatedEquivariantFiberMk S.toIsPrincipalBundle σY p η (z := yCoord z) hz v))
        (fun z p η hz u v ↦ TensorProduct.tmul ℂ (cast (congrArg E (hbase z)) u)
          (associatedEquivariantFiberMk S.toIsPrincipalBundle σ p η.proj (z := proj z)
            ((congrArg qY hz).trans (hpoint z)) v))

private theorem reassociated_fiber_value {V Target : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Target] [Module ℂ Target]
    (i j : V ≃ₗ[ℂ] V) (k : V ≃ₗ[ℂ] Target) (e : Target ≃ₗ[ℂ] Target) (v : V) (w : Target)
    (hi : i v = v) (hj : j v = v) (hk : k v = w) (he : e w = w) :
    e.symm (k (j (i v))) = w := by
  apply e.injective
  rw [e.apply_symm_apply, hi, hj, hk, he]

private theorem exists_reassociated_pullback_of_eq
    {Source Intermediate Product Target Base : Type*}
    [TopologicalSpace Source] [TopologicalSpace Intermediate] [TopologicalSpace Product]
    [TopologicalSpace Target] [TopologicalSpace Base]
    (E : Base → Type*) [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [TopologicalSpace (TotalSpace Unit E)]
    (baseMap : C(Intermediate, Base)) (g : C(Product, Intermediate)) (j : C(Source, Product))
    (p : C(Target, Base)) (q : C(Source, Target))
    (h : ∀ z, baseMap (g (j z)) = p (q z)) :
    ∃ u : Iso (j *ᵖ (g *ᵖ (baseMap *ᵖ E))) (q *ᵖ (p *ᵖ E)),
      ∀ z v, u.linearEquiv z v = cast (congrArg E (h z)) v := by
  let i := pullbackCompIso (E := baseMap *ᵖ E) g j
  let k := pullbackCompIso (E := E) baseMap (g.comp j)
  let l := pullbackCompIso (E := E) p q
  obtain ⟨b, hb⟩ := exists_pullbackIso_of_eq E (baseMap.comp (g.comp j)) (p.comp q)
    (ContinuousMap.ext h)
  refine ⟨i.trans (k.trans (b.trans l.symm)), ?_⟩
  intro z v
  let w : E (p (q z)) := cast (congrArg E (h z)) v
  have hi : i.linearEquiv z v = v := pullbackCompIso_apply (E := baseMap *ᵖ E) g j z v
  have hk : k.linearEquiv z v = v := pullbackCompIso_apply (E := E) baseMap (g.comp j) z v
  have hl : l.linearEquiv z w = w := pullbackCompIso_apply (E := E) p q z w
  have hcast : b.linearEquiv z v = w := hb z v
  exact reassociated_fiber_value (i.linearEquiv z) (k.linearEquiv z)
    (b.linearEquiv z) (l.linearEquiv z) v w hi hk hcast hl

private theorem exists_reassociated_bundle_pullback
    {Source Product Middle Base : Type*} [TopologicalSpace Source] [TopologicalSpace Product]
    [TopologicalSpace Middle] [TopologicalSpace Base]
    (A : Middle → Type*) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    (B : Base → Type*) [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    (q : C(Middle, Base)) (g : C(Product, Middle)) (j : C(Source, Product))
    (p : C(Source, Base)) (h : ∀ x, q (g (j x)) = p x) (d : Iso A (q *ᵖ B)) :
    ∃ v : Iso (j *ᵖ (g *ᵖ A)) (p *ᵖ B), ∀ x w,
      v.linearEquiv x w = cast (congrArg B (h x)) (d.linearEquiv (g (j x)) w) := by
  let i := pullbackCompIso (E := A) g j
  let k := d.pullback (g.comp j)
  let l := pullbackCompIso (E := B) q (g.comp j)
  obtain ⟨b, hb⟩ := exists_pullbackIso_of_eq B (q.comp (g.comp j)) p (ContinuousMap.ext h)
  refine ⟨i.trans (k.trans (l.trans b)), ?_⟩
  intro x w
  let value := d.linearEquiv (g (j x)) w
  have hi : i.linearEquiv x w = w := pullbackCompIso_apply (E := A) g j x w
  have hk : k.linearEquiv x w = value := rfl
  have hl : l.linearEquiv x value = value := pullbackCompIso_apply (E := B) q (g.comp j) x value
  exact compose_fiber_isomorphisms_value i k l b x w w value value _ hi hk hl (hb x value)

private theorem associatedSphereCotangentHomeomorph_proj
    (H : let := associatedSphereChartedSpace S
      let := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S)) :
    let := S.toIsPrincipalBundle
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let e := associatedSphereCotangentHomeomorph S H
    let qY := associatedBundleMap (P := P) (cotangentProjection (n := r) (M := OrthogonalSphere r))
      (fun _ _ ↦ rfl)
    let j := associatedBundlePullbackProdMap («G» := G) («Y» := Y) (projection := projection) f
    ∀ w : W, (e w).proj = qY (j w).2 := by
  intro _ _ _ e qY j w
  let q := smoothAssociatedSphereProjection S
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let split := H.cotangentSplitHomeomorph q hq
  have hsplit (z : NativeCot) : split z = H.cotangentSplitMap q z :=
    (SmoothHorizontalLift.exists_cotangentSplitHomeomorph q hq H).choose_spec.1 z
  have hsplitProj (u) : (split.symm u).proj = u.proj := by
    have hh := congrArg (fun w ↦ w.proj) (split.apply_symm_apply u)
    rw [hsplit] at hh
    exact hh
  change (e w).proj = qY (j w).2
  induction w using Quotient.inductionOn with
  | h w =>
    change (e (associatedBundleMk G Q Y w.1 w.2)).proj = _
    have he := (exists_associatedSphereCotangentHomeomorph S H).choose_spec w.1 w.2
    change e (associatedBundleMk G Q Y w.1 w.2) = _ at he
    rw [he]
    exact hsplitProj _

-- The original paired map and its inverse pullback retain all dependent fiber topologies.
private theorem cast_along_base_equality {Space : Type*} {Fiber : Space → Type*} {base : Space}
    (value : ∀ x, base = x → Fiber x) {x y : Space} (hxy : x = y) (hx : base = x) :
    cast (congrArg Fiber hxy) (value x hx) = value y (hx.trans hxy) := by
  subst y
  rfl

private theorem eq_reassociated_representative {Space : Type*} {Fiber : Space → Type*}
    {base x y : Space} (value : ∀ x, base = x → Fiber x) (hxy : x = y) (hx : base = x)
    (u : Fiber x) (v : Fiber y) (hu : u = value x hx)
    (hv : v = cast (congrArg Fiber hxy) u) : v = value y (hx.trans hxy) :=
  hv.trans ((congrArg (cast (congrArg Fiber hxy)) hu).trans
    (cast_along_base_equality value hxy hx))

private theorem exists_iterated_tensor_comparison {Domain Mid Source Target : Type*}
    [TopologicalSpace Domain] [TopologicalSpace Mid] [TopologicalSpace Source]
    [TopologicalSpace Target] {A B : Source → Type*} {C D : Target → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)] [TopologicalSpace (TotalSpace Unit B)]
    [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)] [TopologicalSpace (TotalSpace Unit C)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)] [TopologicalSpace (TotalSpace Unit D)]
    [IsFiniteRank A] [IsFiniteRank B] [IsFiniteRank C] [IsFiniteRank D]
    (j : C(Mid, Source)) (k : C(Domain, Mid)) (p : C(Domain, Target))
    (u : Iso ((j.comp k) *ᵖ A) (p *ᵖ C)) (v : Iso ((j.comp k) *ᵖ B) (p *ᵖ D)) :
    ∃ a : IteratedPullbackBundleIso (fun z ↦ A z ⊗[ℂ] B z) (fun z ↦ C z ⊗[ℂ] D z)
        j k p (tensorTopology (E := A) (F := B)) (tensorTopology (E := C) (F := D)),
      ∀ z (x : A (j (k z))) (y : B (j (k z))), a.toIso.linearEquiv z (x ⊗ₜ[ℂ] y) =
        u.linearEquiv z x ⊗ₜ[ℂ] v.linearEquiv z y := by
  let q := j.comp k
  let E := fun z ↦ A z ⊗[ℂ] B z
  let eq := pullbackCompIso (E := E) j k
  let toTensor := pullbackTensorIso (E := A) (F := B) q
  let fromTensor := (pullbackTensorIso (E := C) (F := D) p).symm
  let a := eq.trans (toTensor.trans ((u.tensor v).trans fromTensor))
  refine ⟨⟨a⟩, ?_⟩
  intro z x y
  let uz : A (j (k z)) ≃ₗ[ℂ] C (p z) := u.linearEquiv z
  let vz : B (j (k z)) ≃ₗ[ℂ] D (p z) := v.linearEquiv z
  change TensorProduct.congr uz vz (eq.linearEquiv z (x ⊗ₜ[ℂ] y)) = _
  rw [pullbackCompIso_apply]
  exact TensorProduct.congr_tmul uz vz x y

private theorem associatedSphereCotangentTensorIso_of_projection
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (F : OrthogonalSphere r → Type) [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (σ : EquivariantStructure G F)
    (Domain : Type*) [TopologicalSpace Domain]
    (inverse : let := S.toIsPrincipalBundle; C(Domain, W)) (proj : C(Domain, Z))
    (hprojection :
      let := S.toIsPrincipalBundle
      let pY := cotangentProjection (n := r) (M := OrthogonalSphere r)
      let qY : C(AssociatedBundle G P Y, Z) := associatedBundleMap (P := P) pY (fun _ _ ↦ rfl)
      let j : C(W, X × AssociatedBundle G P Y) := associatedBundlePullbackProdMap
        («G» := G) («Y» := Y) (projection := projection) f
      ∀ z : Domain, qY (j (inverse z)).2 = proj z) :
    AssociatedSphereCotangentTensorIsoSpec S E F σ Domain inverse proj := by
  classical
  unfold AssociatedSphereCotangentTensorIsoSpec
  intro _ _ _ _ _ _ pY _ _ σY D DY _ _ _ _ base qY j c A B₀ Pair T
    pairTopology tensorBundleTopology _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let := pairTopology
  let := tensorBundleTopology
  let := pullbackTotalSpaceTopology Pair j pairTopology
  have hpoint (z : Domain) : qY (c z).2 = proj z := hprojection z
  have hjBase (w : W) : f (j w).1 = base (qY (j w).2) := by
    induction w using Quotient.inductionOn with
    | h w => exact w.1.property
  have hbase (z : Domain) : f (c z).1 = base (proj z) :=
    (hjBase (inverse z)).trans (congrArg base (hpoint z))
  let fst : C(X × AssociatedBundle G P Y, X) := ContinuousMap.fst
  let snd : C(X × AssociatedBundle G P Y, AssociatedBundle G P Y) := ContinuousMap.snd
  let fiberComparison := exists_associatedEquivariantFiber_pullback_iso
    S.toIsPrincipalBundle pY (fun _ _ ↦ rfl) F σ
  let d := fiberComparison.choose
  have hd := fiberComparison.choose_spec
  -- Reassociate the original two factor pullbacks before forming their tensor comparison.
  let := Pullback.TotalSpace.topologicalSpace Unit (f *ᵖ E) fst
  let := Pullback.TotalSpace.topologicalSpace Unit DY snd
  let := Pullback.TotalSpace.topologicalSpace Unit A c
  let := Pullback.TotalSpace.topologicalSpace Unit B₀ c
  let := Pullback.TotalSpace.topologicalSpace Unit (f *ᵖ E) (fst.comp c)
  let := Pullback.TotalSpace.topologicalSpace Unit (qY *ᵖ D) (snd.comp c)
  let := Pullback.TotalSpace.topologicalSpace Unit ((base : Z → B) *ᵖ E) proj
  let := Pullback.TotalSpace.topologicalSpace Unit D proj
  let baseComparison := exists_reassociated_pullback_of_eq E f fst c base proj hbase
  let associatedComparison := exists_reassociated_bundle_pullback DY D qY snd c proj hpoint d
  let u := baseComparison.choose
  let v := associatedComparison.choose
  have hu := baseComparison.choose_spec
  have hvValue := associatedComparison.choose_spec
  let assembly := exists_iterated_tensor_comparison j inverse proj u v
  refine ⟨hbase, hpoint, assembly.choose, ?_⟩
  intro z p η hz w t
  let source : DY (c z).2 := associatedEquivariantFiberMk S.toIsPrincipalBundle σY p η hz t
  let basePoint : Z := associatedBundleMk G P (OrthogonalSphere r) p η.proj
  let representative (x : Z) (h : basePoint = x) : D x :=
    associatedEquivariantFiberMk S.toIsPrincipalBundle σ p η.proj h t
  have hv := eq_reassociated_representative representative (hpoint z) (congrArg qY hz)
    (d.linearEquiv (c z).2 source) (v.linearEquiv z source) (hd p η hz t) (hvValue z source)
  exact (assembly.choose_spec z w source).trans (congrArg₂ (TensorProduct.tmul ℂ) (hu z w) hv)


/-- The actual inverse cotangent realization preserves the original associated tensor vectors. -/
theorem exists_associatedSphereCotangentTensorIso
    (H : let := associatedSphereChartedSpace S
      let := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (F : OrthogonalSphere r → Type) [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (σ : EquivariantStructure G F) :
    let := S.toIsPrincipalBundle
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let e := associatedSphereCotangentHomeomorph S H
    let inverse : C(NativeCot, W) := ⟨e.symm, e.symm.continuous⟩
    let proj : C(NativeCot, Z) := ⟨TotalSpace.proj,
      FiberBundle.continuous_proj ((En × Er) →L[ℝ] ℝ) CotFiber⟩
    AssociatedSphereCotangentTensorIsoSpec S E F σ NativeCot inverse proj := by
  intro _ _ _ e inverse proj
  apply associatedSphereCotangentTensorIso_of_projection S E F σ NativeCot inverse proj
  dsimp only
  intro z
  exact (associatedSphereCotangentHomeomorph_proj S H (inverse z)).symm.trans
    (congrArg TotalSpace.proj (e.apply_symm_apply z))

end AtiyahSinger
