/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.HermitianReciprocalCutoff
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleAffineHomotopy
public import LeanPool.AtiyahSinger.Topology.EquivariantKExternalProduct

/-!
# The actual equivariant external product of Hermitian graded boundaries

Public module ID: M1788.

A graded boundary built from full forward maps and their prescribed Hermitian
adjoints represents the original equivariant support product. Its direct
homotopy to the original reciprocal-cutoff boundary has one compact invariant
control and retains all four bundles, actions, signs and forward maps.
The input triples need agree with the full maps only outside their own controls.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback finite_fiber

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [T2Space Y] [LocallyCompactSpace Y]

private theorem cutoff_reciprocal_of_boundary
    {Z : Type*} [TopologicalSpace Z] {E F : Z → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (a : CompactSupportTriple E F) (ρ : C(Z, unitInterval))
    (p : ∀ x, E x →ₗ[ℂ] F x)
    (hp : ∀ x : (a.controlᶜ : Set Z), (a.boundary.linearEquiv x).toLinearMap = p x.val)
    (hzero : ∀ x ∈ a.control, ρ x = 0) (x : Z) :
    a.cutoffLinearMap ρ x = ((ρ x : ℝ) : ℂ) • p x ∧
      (a.inverse.cutoffLinearMap ρ x).comp (p x) = ((ρ x : ℝ) : ℂ) • LinearMap.id ∧
      (p x).comp (a.inverse.cutoffLinearMap ρ x) = ((ρ x : ℝ) : ℂ) • LinearMap.id := by
  classical
  by_cases hx : x ∈ a.control
  · have hforward : a.cutoffLinearMap ρ x = 0 :=
      LinearMap.ext fun w ↦ (a.cutoffLinearMap_apply_of_mem ρ x hx w).trans
        (LinearMap.zero_apply w).symm
    have hbackward : a.inverse.cutoffLinearMap ρ x = 0 :=
      LinearMap.ext fun w ↦ (a.inverse.cutoffLinearMap_apply_of_mem ρ x hx w).trans
        (LinearMap.zero_apply w).symm
    simp only [hforward, hbackward, hzero x hx, Set.Icc.coe_zero, Complex.ofReal_zero,
      zero_smul, LinearMap.zero_comp, LinearMap.comp_zero, and_self]
  · let u := a.boundary.linearEquiv ⟨x, hx⟩
    have hforward : a.cutoffLinearMap ρ x = ((ρ x : ℝ) : ℂ) • u.toLinearMap :=
      LinearMap.ext fun w ↦ a.cutoffLinearMap_apply_of_not_mem ρ x hx w
    have hbackward : a.inverse.cutoffLinearMap ρ x = ((ρ x : ℝ) : ℂ) • u.symm.toLinearMap :=
      LinearMap.ext fun w ↦ a.inverse.cutoffLinearMap_apply_of_not_mem ρ x hx w
    rw [← hp ⟨x, hx⟩, hforward, hbackward]
    refine ⟨rfl, LinearMap.ext fun w ↦ ?_, LinearMap.ext fun w ↦ ?_⟩
    · exact congrArg (((ρ x : ℝ) : ℂ) • ·) (u.symm_apply_apply w)
    · exact (map_smul u ((ρ x : ℝ) : ℂ) (u.symm w)).trans
        (congrArg (((ρ x : ℝ) : ℂ) • ·) (u.apply_symm_apply w))

private theorem enlarge_boundary_linearMap
    {Z : Type*} [TopologicalSpace Z] {E F : Z → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (d : CompactSupportTriple E F) (K : Set Z) (hK : IsCompact K) (hd : d.control ⊆ K)
    (z : (Kᶜ : Set Z)) (p : E z.val →ₗ[ℂ] F z.val)
    (hp : (d.boundary.linearEquiv ⟨z.val, fun h ↦ z.property (hd h)⟩).toLinearMap = p) :
    ((d.enlarge K hK hd).boundary.linearEquiv z).toLinearMap = p :=
  LinearMap.ext fun v ↦ (d.enlarge_apply K hK hd z v).trans (LinearMap.congr_fun hp v)

private theorem reciprocalTensorSymbol_hermitian_cutoff_affine_bijective_of_maps_eq
    {E₀ E₁ F₀ F₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E₁]
    [FiniteDimensional ℂ F₀] [FiniteDimensional ℂ F₁]
    (h₀ : InnerProductSpace.Core ℂ E₀) (h₁ : InnerProductSpace.Core ℂ E₁)
    (k₀ : InnerProductSpace.Core ℂ F₀) (k₁ : InnerProductSpace.Core ℂ F₁)
    (p : E₀ →ₗ[ℂ] E₁) (pi j : E₁ →ₗ[ℂ] E₀)
    (q : F₀ →ₗ[ℂ] F₁) (qi k : F₁ →ₗ[ℂ] F₀)
    (hp : ∀ u v, h₁.inner (p u) v = h₀.inner u (pi v))
    (hq : ∀ u v, k₁.inner (q u) v = k₀.inner u (qi v))
    (r s : unitInterval) (p' : E₀ →ₗ[ℂ] E₁) (q' : F₀ →ₗ[ℂ] F₁)
    (hp' : p' = (r : ℂ) • p ∧
      j.comp p = (r : ℂ) • LinearMap.id ∧ p.comp j = (r : ℂ) • LinearMap.id)
    (hq' : q' = (s : ℂ) • q ∧
      k.comp q = (s : ℂ) • LinearMap.id ∧ q.comp k = (s : ℂ) • LinearMap.id)
    (h : ((r : ℝ) = 1 ∧ Function.Bijective p) ∨ ((s : ℝ) = 1 ∧ Function.Bijective q))
    (t : unitInterval) :
    Function.Bijective ((1 - (t : ℂ)) • reciprocalTensorSymbol p pi q qi +
      (t : ℂ) • reciprocalTensorSymbol p' j q' k) := by
  rw [hp'.1, hq'.1]
  exact reciprocalTensorSymbol_hermitian_cutoff_affine_bijective h₀ h₁ k₀ k₁
    p pi q qi hp hq j k r s r.property.1 s.property.1 hp'.2.1 hp'.2.2 hq'.2.1 hq'.2.2 h t

private theorem cutoff_one_bijective_of_notMem
    {Z : Type*} [TopologicalSpace Z] {E F : Z → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (a : CompactSupportTriple E F) (ρ : C(Z, unitInterval)) (p : ∀ x, E x →ₗ[ℂ] F x)
    (hp : ∀ x : (a.controlᶜ : Set Z), (a.boundary.linearEquiv x).toLinearMap = p x.val)
    (L : Set Z) (ha : a.control ⊆ L) (hone : ∀ x ∉ L, ρ x = 1) (x : Z) (hx : x ∉ L) :
    (ρ x : ℝ) = 1 ∧ Function.Bijective (p x) := by
  let z : (a.controlᶜ : Set Z) := ⟨x, fun hz ↦ hx (ha hz)⟩
  exact ⟨congrArg Subtype.val (hone x hx), hp z ▸ (a.boundary.linearEquiv z).bijective⟩

omit [CompactSpace G] in
private theorem equivariantlyHomotopic_of_affine_models {Z : Type*} [TopologicalSpace Z]
    [MulAction G Z] [ContinuousSMul G Z]
    {A B : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (d e : CompactSupportTriple A B)
    (α : EquivariantStructure G A) (β : EquivariantStructure G B)
    (hd : d.IsEquivariant α β) (he : e.IsEquivariant α β)
    (K : Set Z) (hK : IsCompact K) (hi : ∀ g : G, ∀ z : Z, g • z ∈ K ↔ z ∈ K)
    (hdK : d.control ⊆ K) (heK : e.control ⊆ K)
    (p q : ∀ z, A z →ₗ[ℂ] B z)
    (hp : ∀ z : (Kᶜ : Set Z),
      ((d.enlarge K hK hdK).boundary.linearEquiv z).toLinearMap = p z.val)
    (hq : ∀ z : (Kᶜ : Set Z),
      ((e.enlarge K hK heK).boundary.linearEquiv z).toLinearMap = q z.val)
    (h : ∀ t : I, ∀ z : (Kᶜ : Set Z), Function.Bijective
      ((1 - (t : ℂ)) • p z.val + (t : ℂ) • q z.val)) :
    d.EquivariantlyHomotopic e α β := by
  apply d.equivariantlyHomotopic_of_affine e α β hd he K hK hi hdK heK
  intro t z
  rw [hp z, hq z]
  exact h t z

omit [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] in
private theorem product_cutoff_affine_bijective
    (a : SupportBundleTriple X) (b : SupportBundleTriple Y)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (a.source.Fiber x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (a.target.Fiber x))
    (k₀ : ∀ y, InnerProductSpace.Core ℂ (b.source.Fiber y))
    (k₁ : ∀ y, InnerProductSpace.Core ℂ (b.target.Fiber y))
    (p : ∀ x, a.source.Fiber x →ₗ[ℂ] a.target.Fiber x)
    (pi : ∀ x, a.target.Fiber x →ₗ[ℂ] a.source.Fiber x)
    (q : ∀ y, b.source.Fiber y →ₗ[ℂ] b.target.Fiber y)
    (qi : ∀ y, b.target.Fiber y →ₗ[ℂ] b.source.Fiber y)
    (hp : ∀ x u v, (h₁ x).inner (p x u) v = (h₀ x).inner u (pi x v))
    (hq : ∀ y u v, (k₁ y).inner (q y u) v = (k₀ y).inner u (qi y v))
    (ha : ∀ x : (a.datum.controlᶜ : Set X),
      (a.datum.boundary.linearEquiv x).toLinearMap = p x.val)
    (hb : ∀ y : (b.datum.controlᶜ : Set Y),
      (b.datum.boundary.linearEquiv y).toLinearMap = q y.val)
    (ρ : C(X, I)) (τ : C(Y, I)) (L : Set X) (M : Set Y)
    (haL : a.datum.control ⊆ L) (hbM : b.datum.control ⊆ M)
    (hρzero : ∀ x ∈ a.datum.control, ρ x = 0) (hτzero : ∀ y ∈ b.datum.control, τ y = 0)
    (hρone : ∀ x ∉ L, ρ x = 1) (hτone : ∀ y ∉ M, τ y = 1)
    (z : X × Y) (hout : z ∉ L ×ˢ M) (t : I) :
    Function.Bijective ((1 - (t : ℂ)) • reciprocalTensorSymbol (p z.1) (pi z.1) (q z.2) (qi z.2) +
      (t : ℂ) • reciprocalTensorSymbol (a.datum.cutoffLinearMap ρ z.1)
        (a.datum.inverse.cutoffLinearMap ρ z.1) (b.datum.cutoffLinearMap τ z.2)
        (b.datum.inverse.cutoffLinearMap τ z.2)) := by
  have hcutX := cutoff_reciprocal_of_boundary a.datum ρ p ha hρzero z.1
  have hcutY := cutoff_reciprocal_of_boundary b.datum τ q hb hτzero z.2
  have hdom : ((ρ z.1 : ℝ) = 1 ∧ Function.Bijective (p z.1)) ∨
      ((τ z.2 : ℝ) = 1 ∧ Function.Bijective (q z.2)) := by
    rcases not_and_or.mp (show ¬ (z.1 ∈ L ∧ z.2 ∈ M) from hout) with hx | hy
    · exact Or.inl (cutoff_one_bijective_of_notMem a.datum ρ p ha L
        haL hρone z.1 hx)
    · exact Or.inr (cutoff_one_bijective_of_notMem b.datum τ q hb M
        hbM hτone z.2 hy)
  let Lx := a.datum.cutoffLinearMap ρ z.1
  let Ly := b.datum.cutoffLinearMap τ z.2
  let Lxi := a.datum.inverse.cutoffLinearMap ρ z.1
  let Lyi := b.datum.inverse.cutoffLinearMap τ z.2
  have hbij := @reciprocalTensorSymbol_hermitian_cutoff_affine_bijective_of_maps_eq
    (a.source.Fiber z.1) (a.target.Fiber z.1)
    (b.source.Fiber z.2) (b.target.Fiber z.2)
    _ _ _ _ _ _ _ _
    (finite_fiber (E := a.source.Fiber) z.1)
    (finite_fiber (E := a.target.Fiber) z.1)
    (finite_fiber (E := b.source.Fiber) z.2)
    (finite_fiber (E := b.target.Fiber) z.2)
    (h₀ z.1) (h₁ z.1) (k₀ z.2) (k₁ z.2)
    (p z.1) (pi z.1) Lxi (q z.2) (qi z.2) Lyi
    (hp z.1) (hq z.2) (ρ z.1) (τ z.2) Lx Ly
    hcutX hcutY hdom t
  exact hbij

omit [CompactSpace G] in
private theorem equivariantlyHomotopic_of_cutoff_models {Z : Type*} [TopologicalSpace Z]
    [MulAction G Z] [ContinuousSMul G Z]
    {A B : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (d e : CompactSupportTriple A B)
    (α : EquivariantStructure G A) (β : EquivariantStructure G B)
    (hd : d.IsEquivariant α β) (he : e.IsEquivariant α β)
    (L : Set Z) (hL : IsCompact L) (hi : ∀ g : G, ∀ z : Z, g • z ∈ L ↔ z ∈ L)
    (heL : e.control ⊆ L)
    (p q : ∀ z, A z →ₗ[ℂ] B z)
    (hp : ∀ z : (d.controlᶜ : Set Z), (d.boundary.linearEquiv z).toLinearMap = p z.val)
    (hq : ∀ z : (e.controlᶜ : Set Z), (e.boundary.linearEquiv z).toLinearMap = q z.val)
    (h : ∀ (t : I) (z : Z), z ∉ L →
      Function.Bijective ((1 - (t : ℂ)) • p z + (t : ℂ) • q z)) :
    d.EquivariantlyHomotopic e α β := by
  let K := L ∪ d.control
  have hK : IsCompact K := hL.union d.isCompact_control
  have hdK : d.control ⊆ K := Set.subset_union_right
  have heK : e.control ⊆ K := heL.trans Set.subset_union_left
  exact equivariantlyHomotopic_of_affine_models d e α β hd he K hK
    (fun g z ↦ or_congr (hi g z) (hd.invariant_control g z)) hdK heK p q
    (fun z ↦ enlarge_boundary_linearMap d K hK hdK z (p z.val) (hp _))
    (fun z ↦ enlarge_boundary_linearMap e K hK heK z (q z.val) (hq _))
    (fun t z ↦ h t z.val (fun hz ↦ z.property (Or.inl hz)))

private theorem equivariant_class_eq_of_cutoff_models {Z : Type*} [TopologicalSpace Z]
    [LocallyCompactSpace Z] [T2Space Z]
    [MulAction G Z] [ContinuousSMul G Z]
    (e : EquivariantSupportBundleTriple G Z)
    (d : CompactSupportTriple e.1.source.Fiber e.1.target.Fiber)
    (hd : d.IsEquivariant e.2.sourceAction e.2.targetAction)
    (L : Set Z) (hL : IsCompact L) (hi : ∀ g : G, ∀ z : Z, g • z ∈ L ↔ z ∈ L)
    (heL : e.1.datum.control ⊆ L)
    (p q : ∀ z, e.1.source.Fiber z →ₗ[ℂ] e.1.target.Fiber z)
    (hp : ∀ z : (d.controlᶜ : Set Z), (d.boundary.linearEquiv z).toLinearMap = p z.val)
    (hq : ∀ z : (e.1.datum.controlᶜ : Set Z),
      (e.1.datum.boundary.linearEquiv z).toLinearMap = q z.val)
    (h : ∀ (t : I) (z : Z), z ∉ L →
      Function.Bijective ((1 - (t : ℂ)) • p z + (t : ℂ) • q z)) :
    e.kZeroClass = (EquivariantSupportBundleTriple.ofBoundary e.1.source e.1.target
      d e.2.sourceAction e.2.targetAction hd).kZeroClass := by
  have H := equivariantlyHomotopic_of_cutoff_models d e.1.datum e.2.sourceAction e.2.targetAction
    hd e.2.isEquivariant L hL hi heL p q hp hq h
  exact (equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
    e.1.source e.1.target e.2.sourceAction e.2.targetAction
    d e.1.datum hd e.2.isEquivariant H).symm

private theorem equivariantProduct_cutoff_class_eq_of_affine
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (p : ∀ x, a.1.source.Fiber x →ₗ[ℂ] a.1.target.Fiber x)
    (pi : ∀ x, a.1.target.Fiber x →ₗ[ℂ] a.1.source.Fiber x)
    (q : ∀ y, b.1.source.Fiber y →ₗ[ℂ] b.1.target.Fiber y)
    (qi : ∀ y, b.1.target.Fiber y →ₗ[ℂ] b.1.source.Fiber y)
    (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (haU : a.1.datum.control ⊆ U)
    (L : Set X) (hL : IsCompact L)
    (hρzero : ∀ x ∈ U, ρ x = 0) (hρone : ∀ x ∉ L, ρ x = 1)
    (τ : C(Y, I)) (V : Set Y) (hV : IsOpen V) (hbV : b.1.datum.control ⊆ V)
    (M : Set Y) (hM : IsCompact M)
    (hτzero : ∀ y ∈ V, τ y = 0) (hτone : ∀ y ∉ M, τ y = 1)
    (hρi : ∀ (g : G) (x : X), ρ (g • x) = ρ x)
    (hLi : ∀ (g : G) (x : X), g • x ∈ L ↔ x ∈ L)
    (hτi : ∀ (g : G) (y : Y), τ (g • y) = τ y)
    (hMi : ∀ (g : G) (y : Y), g • y ∈ M ↔ y ∈ M) :
    let e := supportedEquivariantExternalProductTriple a b
      ρ U hU haU hρzero L hL hρone τ V hV hbV hτzero M hM hτone hρi hLi hτi hMi
    let dmap (z : X × Y) : e.1.source.Fiber z →ₗ[ℂ] e.1.target.Fiber z :=
      reciprocalTensorSymbol (p z.1) (pi z.1) (q z.2) (qi z.2)
    let emap (z : X × Y) : e.1.source.Fiber z →ₗ[ℂ] e.1.target.Fiber z :=
      reciprocalTensorSymbol (a.1.datum.cutoffLinearMap ρ z.1)
        (a.1.datum.inverse.cutoffLinearMap ρ z.1) (b.1.datum.cutoffLinearMap τ z.2)
        (b.1.datum.inverse.cutoffLinearMap τ z.2)
    ∀ (d : CompactSupportTriple e.1.source.Fiber e.1.target.Fiber)
      (hd : d.IsEquivariant e.2.sourceAction e.2.targetAction),
      (∀ z : (d.controlᶜ : Set (X × Y)), (d.boundary.linearEquiv z).toLinearMap = dmap z.val) →
      (∀ (t : I) (z : X × Y), z ∉ L ×ˢ M →
        Function.Bijective ((1 - (t : ℂ)) • dmap z + (t : ℂ) • emap z)) →
      e.kZeroClass = (EquivariantSupportBundleTriple.ofBoundary e.1.source e.1.target
        d e.2.sourceAction e.2.targetAction hd).kZeroClass := by
  intro e dmap emap d hd hdmap hbij
  have hinv (g : G) (z : X × Y) : g • z ∈ L ×ˢ M ↔ z ∈ L ×ˢ M :=
    and_congr (hLi g z.1) (hMi g z.2)
  have hcontrol : e.1.datum.control ⊆ L ×ˢ M := Set.Subset.rfl
  have hemap (z : (e.1.datum.controlᶜ : Set (X × Y))) :
      (e.1.datum.boundary.linearEquiv z).toLinearMap = emap z.val := rfl
  clear_value dmap emap e
  exact equivariant_class_eq_of_cutoff_models e d hd (L ×ˢ M)
    (hL.prod hM) hinv hcontrol dmap emap hdmap hemap hbij

-- The entire affine cylinder uses the original reciprocal product and its original actions.
/-- A prescribed full Hermitian graded boundary represents the actual equivariant product. -/
theorem equivariantSupportKZeroExternalProduct_eq_of_hermitian
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (h₀ : ∀ x, InnerProductSpace.Core ℂ (a.1.source.Fiber x))
    (h₁ : ∀ x, InnerProductSpace.Core ℂ (a.1.target.Fiber x))
    (k₀ : ∀ y, InnerProductSpace.Core ℂ (b.1.source.Fiber y))
    (k₁ : ∀ y, InnerProductSpace.Core ℂ (b.1.target.Fiber y))
    (p : ∀ x, a.1.source.Fiber x →ₗ[ℂ] a.1.target.Fiber x)
    (pi : ∀ x, a.1.target.Fiber x →ₗ[ℂ] a.1.source.Fiber x)
    (q : ∀ y, b.1.source.Fiber y →ₗ[ℂ] b.1.target.Fiber y)
    (qi : ∀ y, b.1.target.Fiber y →ₗ[ℂ] b.1.source.Fiber y)
    (hp : ∀ x u v, (h₁ x).inner (p x u) v = (h₀ x).inner u (pi x v))
    (hq : ∀ y u v, (k₁ y).inner (q y u) v = (k₀ y).inner u (qi y v))
    (ha : ∀ x : (a.1.datum.controlᶜ : Set X),
      (a.1.datum.boundary.linearEquiv x).toLinearMap = p x.val)
    (hb : ∀ y : (b.1.datum.controlᶜ : Set Y),
      (b.1.datum.boundary.linearEquiv y).toLinearMap = q y.val)
    (d : CompactSupportTriple (a.1.externalProductSource b.1).Fiber
      (a.1.externalProductTarget b.1).Fiber)
    (hd : d.IsEquivariant (a.externalProductSourceAction b) (a.externalProductTargetAction b))
    (hformula : ∀ z : (d.controlᶜ : Set (X × Y)),
      (d.boundary.linearEquiv z).toLinearMap =
        reciprocalTensorSymbol (p z.val.1) (pi z.val.1) (q z.val.2) (qi z.val.2)) :
    equivariantSupportKZeroExternalProduct a.kZeroClass b.kZeroClass =
      (EquivariantSupportBundleTriple.ofBoundary (a.1.externalProductSource b.1)
        (a.1.externalProductTarget b.1) d
        (a.externalProductSourceAction b) (a.externalProductTargetAction b) hd).kZeroClass := by
  classical
  -- Choose invariant cutoffs for the actual input triples, with their actual zero neighborhoods.
  obtain ⟨U, hU, haU, _, L, hL, hUL, hLi, ρ, hρi, hρzero, hρone⟩ :=
    exists_invariant_time_cutoff (G := G) a.1.datum.control a.1.datum.isCompact_control
  obtain ⟨V, hV, hbV, _, M, hM, hVM, hMi, τ, hτi, hτzero, hτone⟩ :=
    exists_invariant_time_cutoff (G := G) b.1.datum.control b.1.datum.isCompact_control
  have hproduct := equivariantSupportKZeroExternalProduct_class a b
    ρ U hU haU hρzero L hL hρone τ V hV hbV hτzero M hM hτone hρi hLi hτi hMi
  have hpoint (t : I) (z : X × Y) (hz : z ∉ L ×ˢ M) :=
    product_cutoff_affine_bijective a.1 b.1 h₀ h₁ k₀ k₁ p pi q qi hp hq ha hb ρ τ L M
      (haU.trans hUL) (hbV.trans hVM) (fun x hx ↦ hρzero x (haU hx))
      (fun y hy ↦ hτzero y (hbV hy)) hρone hτone z hz t
  exact hproduct.trans (equivariantProduct_cutoff_class_eq_of_affine a b p pi q qi
    ρ U hU haU L hL hρzero hρone τ V hV hbV M hM hτzero hτone hρi hLi hτi hMi
    d hd hformula hpoint)

end AtiyahSinger.ComplexBundle
