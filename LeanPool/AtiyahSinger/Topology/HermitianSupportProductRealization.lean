/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ReciprocalTensorTransport
public import LeanPool.AtiyahSinger.Topology.EquivariantHermitianProductRealization
public import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

/-!
# The original full Hermitian supported product

Public module ID: M1905.

The full forward maps and their specified adjoints give the actual
reciprocal tensor block on the original tensor bundles. Its control is the product
of the original two controls. The existing equivariant product theorem, with
identity actions, supplies the ordinary class comparison. No compactness of
either base or global constant rank is required.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback isFiniteRank_restrict finite_fiber

@[instance_reducible]
private def identityMulAction (Z : Type*) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def identityEquivariantTriple {Z : Type*} [TopologicalSpace Z]
    (c : SupportBundleTriple Z) :
    letI := identityMulAction Z
    letI : ContinuousSMul Unit Z := ⟨continuous_snd⟩
    EquivariantSupportBundleTriple Unit Z := by
  letI := identityMulAction Z
  letI : ContinuousSMul Unit Z := ⟨continuous_snd⟩
  let action (E : FiniteBundle Z) : EquivariantStructure Unit E.Fiber :=
    { linearMap _ _ := LinearMap.id
      one_map _ _ := rfl
      mul_map _ _ _ _ := rfl
      continuous_action := continuous_snd }
  exact ⟨c, action c.source, action c.target,
    ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩⟩

private theorem identityEquivariantTriple_fst {Z : Type*} [TopologicalSpace Z]
    (c : SupportBundleTriple Z) : (identityEquivariantTriple c).1 = c := rfl

private theorem forget_equivariant_product_class
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    {c : EquivariantSupportTripleKZero G (X × Y)}
    (h : c = equivariantSupportKZeroExternalProduct a.kZeroClass b.kZeroClass) :
    supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget c) =
      compactSupportKZeroExternalProduct a.1.compactSupportClass b.1.compactSupportClass := by
  rw [h, equivariantSupportKZeroExternalProduct_forget]
  simp only [equivariantSupportTripleKZeroForget_apply, supportTripleKZeroToCompactSupport_apply]

-- The identity-action comparison retains the original dependent external-product bundles.
private theorem exists_small_hermitianSupportProduct
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (a : SupportBundleTriple X) (b : SupportBundleTriple Y)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (a.source.Fiber x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (a.target.Fiber x))
    (k₀ : ∀ y, InnerProductSpace.Core ℂ (b.source.Fiber y))
    (k₁ : ∀ y, InnerProductSpace.Core ℂ (b.target.Fiber y))
    (p : Hom a.source.Fiber a.target.Fiber)
    (pi : Hom a.target.Fiber a.source.Fiber)
    (q : Hom b.source.Fiber b.target.Fiber)
    (qi : Hom b.target.Fiber b.source.Fiber)
    (hp : ∀ x u v, (h₁ x).inner (p.linearMap x u) v =
      (h₀ x).inner u (pi.linearMap x v))
    (hq : ∀ y u v, (k₁ y).inner (q.linearMap y u) v =
      (k₀ y).inner u (qi.linearMap y v))
    (ha : ∀ x : (a.datum.controlᶜ : Set X),
      (a.datum.boundary.linearEquiv x).toLinearMap = p.linearMap x.val)
    (hb : ∀ y : (b.datum.controlᶜ : Set Y),
      (b.datum.boundary.linearEquiv y).toLinearMap = q.linearMap y.val) :
    ∃ d : CompactSupportTriple (a.externalProductSource b).Fiber
        (a.externalProductTarget b).Fiber,
      d.control = a.datum.control ×ˢ b.datum.control ∧
      (∀ z : (d.controlᶜ : Set (X × Y)), (d.boundary.linearEquiv z).toLinearMap =
        reciprocalTensorSymbol (p.linearMap z.val.1) (pi.linearMap z.val.1)
          (q.linearMap z.val.2) (qi.linearMap z.val.2)) ∧
      d.compactSupportClass =
        compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass := by
  let := identityMulAction X
  let := identityMulAction Y
  let : ContinuousSMul Unit X := ⟨continuous_snd⟩
  let : ContinuousSMul Unit Y := ⟨continuous_snd⟩
  -- Identity actions keep the input bundles, full maps, and boundaries literally unchanged.
  let A := identityEquivariantTriple a
  let B := identityEquivariantTriple b
  let construction := exists_equivariantHermitianSupportProduct A B h₀ h₁ k₀ k₁
    p pi q qi hp hq (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ha hb
  let d := construction.choose
  have hd := construction.choose_spec.1
  have hformula := construction.choose_spec.2.choose_spec.1
  have hclass := construction.choose_spec.2.choose_spec.2
  have H := forget_equivariant_product_class A B hclass
  have hdClass := compactSupportTriple_compactSupportClass_ofBoundary
    (a.externalProductSource b) (a.externalProductTarget b) d
  refine ⟨d, hd, hformula, hdClass.trans ?_⟩
  simpa only [equivariantSupportTripleKZeroForget_apply, supportTripleKZeroToCompactSupport_apply,
    d, construction, A, B, identityEquivariantTriple_fst] using H


@[instance_reducible]
private def transportedHermitianCore {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (h : InnerProductSpace.Core ℂ V)
    (e : V ≃ₗ[ℂ] W) : InnerProductSpace.Core ℂ W :=
  { inner u v := h.inner (e.symm u) (e.symm v)
    conj_inner_symm u v := h.conj_inner_symm _ _
    re_inner_nonneg u := h.re_inner_nonneg _
    add_left u v w := by rw [map_add, h.add_left]
    smul_left u v c := by rw [map_smul, h.smul_left]
    definite u hu := e.symm.injective ((h.definite _ hu).trans (map_zero e.symm).symm) }


private theorem transportedHermitianCore_isAdjoint
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    (h : InnerProductSpace.Core ℂ V) (k : InnerProductSpace.Core ℂ W)
    (e : V ≃ₗ[ℂ] V') (f : W ≃ₗ[ℂ] W') (p : V →ₗ[ℂ] W) (q : W →ₗ[ℂ] V)
    (hp : ∀ u v, k.inner (p u) v = h.inner u (q v)) (u : V') (v : W') :
    (transportedHermitianCore k f).inner (f (p (e.symm u))) v =
      (transportedHermitianCore h e).inner u (e (q (f.symm v))) := by
  change k.inner (f.symm (f (p (e.symm u)))) (f.symm v) =
    h.inner (e.symm u) (e.symm (e (q (f.symm v))))
  rw [f.symm_apply_apply, e.symm_apply_apply]
  exact hp _ _


private theorem congr_boundary_linearMap_of_intertwines
    {Z : Type*} [TopologicalSpace Z] {E₀ E₁ F₀ F₁ : Z → Type*}
    [∀ z, AddCommGroup (E₀ z)] [∀ z, Module ℂ (E₀ z)]
    [∀ z, AddCommGroup (E₁ z)] [∀ z, Module ℂ (E₁ z)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit E₀)] [TopologicalSpace (TotalSpace Unit E₁)]
    [TopologicalSpace (TotalSpace Unit F₀)] [TopologicalSpace (TotalSpace Unit F₁)]
    (d : CompactSupportTriple F₀ F₁) (e : Iso E₀ F₀) (f : Iso E₁ F₁)
    (p : ∀ z, F₀ z →ₗ[ℂ] F₁ z) (q : ∀ z, E₀ z →ₗ[ℂ] E₁ z)
    (hp : ∀ z : (d.controlᶜ : Set Z), (d.boundary.linearEquiv z).toLinearMap = p z.val)
    (hq : ∀ z v, f.linearEquiv z (q z v) = p z (e.linearEquiv z v))
    (z : ((d.congr e.symm f.symm).controlᶜ : Set Z)) :
    ((d.congr e.symm f.symm).boundary.linearEquiv z).toLinearMap = q z.val := by
  apply LinearMap.ext
  intro v
  change (f.linearEquiv z.val).symm (d.boundary.linearEquiv z (e.linearEquiv z.val v)) = _
  apply (f.linearEquiv z.val).symm_apply_eq.mpr
  let z' : (d.controlᶜ : Set Z) := ⟨z.val, z.property⟩
  let b : F₀ z.val ≃ₗ[ℂ] F₁ z.val := d.boundary.linearEquiv z'
  have h : b.toLinearMap = p z.val := hp z'
  exact (congrArg (fun m : F₀ z.val →ₗ[ℂ] F₁ z.val ↦ m (e.linearEquiv z.val v)) h).trans
    (hq z.val v).symm


private theorem exists_congrTriple_of_intertwines
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] {E₀ E₁ F₀ F₁ : Z → Type*}
    [∀ z, AddCommGroup (E₀ z)] [∀ z, Module ℂ (E₀ z)]
    [∀ z, AddCommGroup (E₁ z)] [∀ z, Module ℂ (E₁ z)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit E₀)] [TopologicalSpace (TotalSpace Unit E₁)]
    [TopologicalSpace (TotalSpace Unit F₀)] [TopologicalSpace (TotalSpace Unit F₁)]
    [IsFiniteRank E₀] [IsFiniteRank E₁] [IsFiniteRank F₀] [IsFiniteRank F₁]
    (d : CompactSupportTriple F₀ F₁) (e : Iso E₀ F₀) (f : Iso E₁ F₁)
    (p : ∀ z, F₀ z →ₗ[ℂ] F₁ z) (q : ∀ z, E₀ z →ₗ[ℂ] E₁ z)
    (hp : ∀ z : (d.controlᶜ : Set Z), (d.boundary.linearEquiv z).toLinearMap = p z.val)
    (hq : ∀ z v, f.linearEquiv z (q z v) = p z (e.linearEquiv z v))
    (K : Set Z) (x : CompactSupportKZero Z) (hc : d.control = K)
    (hx : d.compactSupportClass = x) :
    ∃ a : CompactSupportTriple E₀ E₁, a.control = K ∧
      (∀ z : (a.controlᶜ : Set Z), (a.boundary.linearEquiv z).toLinearMap = q z.val) ∧
      a.compactSupportClass = x := by
  refine ⟨d.congr e.symm f.symm, hc, ?_, (d.compactSupportClass_congr e.symm f.symm).trans hx⟩
  exact congr_boundary_linearMap_of_intertwines d e f p q hp hq


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  {E₀ E₁ : X → Type*} {F₀ F₁ : Y → Type*}
  [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
  [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
  [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
  [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
  [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
  [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]

local notation "πX" => (ContinuousMap.fst : C(X × Y, X))
local notation "πY" => (ContinuousMap.snd : C(X × Y, Y))
local notation "Source" => fun z : X × Y ↦
  ((πX *ᵖ E₀) z ⊗[ℂ] (πY *ᵖ F₀) z) × ((πX *ᵖ E₁) z ⊗[ℂ] (πY *ᵖ F₁) z)
local notation "Target" => fun z : X × Y ↦
  ((πX *ᵖ E₁) z ⊗[ℂ] (πY *ᵖ F₀) z) × ((πX *ᵖ E₀) z ⊗[ℂ] (πY *ᵖ F₁) z)

-- Four independent universe levels are compared through their actual tensor bundle maps.
/-- Full maps and their Hermitian adjoints realize the product class
on the original arbitrary-universe fibers. -/
theorem exists_hermitianSupportProduct
    (a : CompactSupportTriple E₀ E₁) (b : CompactSupportTriple F₀ F₁)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (k₀ : ∀ y, InnerProductSpace.Core ℂ (F₀ y))
    (k₁ : ∀ y, InnerProductSpace.Core ℂ (F₁ y))
    (p : Hom E₀ E₁) (pi : Hom E₁ E₀) (q : Hom F₀ F₁) (qi : Hom F₁ F₀)
    (hp : ∀ x u v, (h₁ x).inner (p.linearMap x u) v =
      (h₀ x).inner u (pi.linearMap x v))
    (hq : ∀ y u v, (k₁ y).inner (q.linearMap y u) v =
      (k₀ y).inner u (qi.linearMap y v))
    (ha : ∀ x : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv x).toLinearMap = p.linearMap x.val)
    (hb : ∀ y : (b.controlᶜ : Set Y),
      (b.boundary.linearEquiv y).toLinearMap = q.linearMap y.val) :
    ∃ d : CompactSupportTriple Source Target,
      d.control = a.control ×ˢ b.control ∧
      (∀ z : (d.controlᶜ : Set (X × Y)), (d.boundary.linearEquiv z).toLinearMap =
        reciprocalTensorSymbol (p.linearMap z.val.1) (pi.linearMap z.val.1)
          (q.linearMap z.val.2) (qi.linearMap z.val.2)) ∧
      d.compactSupportClass =
        compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass := by
  classical
  let e₀ := smallBundleIso E₀
  let e₁ := smallBundleIso E₁
  let f₀ := smallBundleIso F₀
  let f₁ := smallBundleIso F₁
  -- Resizing transports the specified forms and both directions of each full map together.
  let P := e₁.toHom.comp (p.comp e₀.symm.toHom)
  let Pi := e₀.toHom.comp (pi.comp e₁.symm.toHom)
  let Q := f₁.toHom.comp (q.comp f₀.symm.toHom)
  let Qi := f₀.toHom.comp (qi.comp f₁.symm.toHom)
  have hP (x : X) (u : (smallBundle E₀).Fiber x) (v : (smallBundle E₁).Fiber x) :
      (transportedHermitianCore (h₁ x) (e₁.linearEquiv x)).inner (P.linearMap x u) v =
        (transportedHermitianCore (h₀ x) (e₀.linearEquiv x)).inner u (Pi.linearMap x v) :=
    transportedHermitianCore_isAdjoint (h₀ x) (h₁ x) (e₀.linearEquiv x) (e₁.linearEquiv x)
      (p.linearMap x) (pi.linearMap x) (hp x) u v
  have hQ (y : Y) (u : (smallBundle F₀).Fiber y) (v : (smallBundle F₁).Fiber y) :
      (transportedHermitianCore (k₁ y) (f₁.linearEquiv y)).inner (Q.linearMap y u) v =
        (transportedHermitianCore (k₀ y) (f₀.linearEquiv y)).inner u (Qi.linearMap y v) :=
    transportedHermitianCore_isAdjoint (k₀ y) (k₁ y) (f₀.linearEquiv y) (f₁.linearEquiv y)
      (q.linearMap y) (qi.linearMap y) (hq y) u v
  have hA (x : (a.toSupportBundleTriple.datum.controlᶜ : Set X)) :
      (a.toSupportBundleTriple.datum.boundary.linearEquiv x).toLinearMap = P.linearMap x.val := by
    apply LinearMap.ext
    intro v
    let d : E₀ x.val ≃ₗ[ℂ] E₁ x.val := a.boundary.linearEquiv x
    have hd : d.toLinearMap = p.linearMap x.val := ha x
    exact congrArg (e₁.linearEquiv x)
      (LinearMap.congr_fun hd ((e₀.linearEquiv x).symm v))
  have hB (y : (b.toSupportBundleTriple.datum.controlᶜ : Set Y)) :
      (b.toSupportBundleTriple.datum.boundary.linearEquiv y).toLinearMap = Q.linearMap y.val := by
    apply LinearMap.ext
    intro v
    let d : F₀ y.val ≃ₗ[ℂ] F₁ y.val := b.boundary.linearEquiv y
    have hd : d.toLinearMap = q.linearMap y.val := hb y
    exact congrArg (f₁.linearEquiv y)
      (LinearMap.congr_fun hd ((f₀.linearEquiv y).symm v))
  let product := exists_small_hermitianSupportProduct
    a.toSupportBundleTriple b.toSupportBundleTriple
    (fun x ↦ transportedHermitianCore (h₀ x) (e₀.linearEquiv x))
    (fun x ↦ transportedHermitianCore (h₁ x) (e₁.linearEquiv x))
    (fun y ↦ transportedHermitianCore (k₀ y) (f₀.linearEquiv y))
    (fun y ↦ transportedHermitianCore (k₁ y) (f₁.linearEquiv y)) P Pi Q Qi hP hQ hA hB
  let d₀ := product.choose
  have hd₀ := product.choose_spec.1
  have hformula := product.choose_spec.2.1
  have hclass := product.choose_spec.2.2
  let eS := ((e₀.pullback πX).tensor (f₀.pullback πY)).sum
    ((e₁.pullback πX).tensor (f₁.pullback πY))
  let eT := ((e₁.pullback πX).tensor (f₀.pullback πY)).sum
    ((e₀.pullback πX).tensor (f₁.pullback πY))
  let originalSymbol (z : X × Y) : Source z →ₗ[ℂ] Target z :=
    reciprocalTensorSymbol (p.linearMap z.1) (pi.linearMap z.1) (q.linearMap z.2) (qi.linearMap z.2)
  let resizedSymbol (z : X × Y) :=
    reciprocalTensorSymbol (P.linearMap z.1) (Pi.linearMap z.1) (Q.linearMap z.2) (Qi.linearMap z.2)
  have hintertwines (z : X × Y) (v : Source z) :
      eT.linearEquiv z (originalSymbol z v) = resizedSymbol z (eS.linearEquiv z v) :=
    LinearMap.congr_fun (reciprocalTensorSymbol_congr
      (e₀.linearEquiv z.1) (e₁.linearEquiv z.1) (f₀.linearEquiv z.2) (f₁.linearEquiv z.2)
      (p.linearMap z.1) (pi.linearMap z.1) (q.linearMap z.2) (qi.linearMap z.2)) v
  exact exists_congrTriple_of_intertwines d₀ eS eT resizedSymbol originalSymbol
    hformula hintertwines _ _ hd₀ hclass

end AtiyahSinger.ComplexBundle
