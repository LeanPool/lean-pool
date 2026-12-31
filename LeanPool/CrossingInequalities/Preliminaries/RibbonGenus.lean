/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.Contraction
public import LeanPool.CrossingInequalities.Preliminaries.Dart

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Monotonicity of orientable genus under graph minors

The proof compares permutations on darts under a graph copy or an edge contraction.
-/

public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### Dart Reversal, Rotation Systems, and Combinatorial Genus -/

section BasicDefinitions

variable {V : Type*} (H : SimpleGraph V)

/-- `dartSymmPerm H` has no fixed points. -/
theorem dartSymmPerm_ne (d : H.Dart) : dartSymmPerm H d ≠ d := H.dartSymmPerm_ne_self d

/-- A permutation `ρ : Perm H.Dart` is a **graph rotation system** on `H`
(`SimpleGraph.IsGraphRotation H ρ`) if its cycles partition `H.Dart` into the stars of vertices:
two darts lie in the same cycle of `ρ` if and only if they share the same source vertex `.fst`. -/
@[expose] def IsGraphRotation (ρ : Perm H.Dart) : Prop :=
  ∀ d₁ d₂ : H.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst

@[simp, grind =]
lemma isGraphRotation_iff (ρ : Perm H.Dart) :
    IsGraphRotation H ρ ↔ ∀ d₁ d₂ : H.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := Iff.rfl

end BasicDefinitions

section PermHelpers

private lemma permCongr_one' {X Y : Type*} (e : X ≃ Y) : e.permCongr 1 = 1 :=
  Equiv.ext fun y ↦ by simp [Equiv.permCongr_apply]

private lemma permCongr_inv' {X Y : Type*} (e : X ≃ Y) (g : Perm X) :
    e.permCongr g⁻¹ = (e.permCongr g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← Equiv.permCongr_mul, mul_inv_cancel, permCongr_one'])

private lemma permCongr_zpow' {X Y : Type*} (e : X ≃ Y) (g : Perm X) (k : ℤ) :
    e.permCongr (g ^ k) = e.permCongr g ^ k := by
  refine Int.induction_on k (by simpa using permCongr_one' e) ?_ ?_
  · intro n ih; rw [zpow_add, zpow_one, zpow_add, zpow_one, Equiv.permCongr_mul, ih]
  · intro n ih
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Equiv.permCongr_mul,
      ih, permCongr_inv']

private lemma sameCycle_permCongr_iff {X Y : Type*} (e : X ≃ Y) (ρ : Perm X) (a b : Y) :
    (e.permCongr ρ).SameCycle a b ↔ ρ.SameCycle (e.symm a) (e.symm b) := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (e.permCongr ρ ^ k) a = b := hk
    rw [← permCongr_zpow'] at hk'
    exact ⟨k, by simpa [Equiv.permCongr_apply] using congrArg e.symm hk'⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← permCongr_zpow']
    simpa [Equiv.permCongr_apply] using congrArg e hk

private lemma sigmaCongrRight_zpow {ι : Type*} {α : ι → Type*} (σ : ∀ i, Perm (α i)) (k : ℤ) :
    Equiv.Perm.sigmaCongrRight σ ^ k = Equiv.Perm.sigmaCongrRight (fun i ↦ σ i ^ k) := by
  refine Int.induction_on k (Equiv.ext fun ⟨i, x⟩ ↦ by simp) ?_ ?_
  · intro n ih; rw [zpow_add, zpow_one, ih]
    exact Equiv.ext fun ⟨i, x⟩ ↦ Sigma.ext rfl (heq_of_eq (by
      change (σ i ^ (n : ℤ)) (σ i x) = (σ i ^ ((n : ℤ) + 1)) x; rw [zpow_add, zpow_one]; rfl))
  · intro n ih; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih]
    exact Equiv.ext fun ⟨i, x⟩ ↦ Sigma.ext rfl (heq_of_eq (by
      change (σ i ^ (-(n : ℤ))) ((σ i)⁻¹ x) = (σ i ^ (-(n : ℤ) + -1)) x
      rw [zpow_add, zpow_neg_one]; rfl))

private lemma finRotate_sameCycle (n : ℕ) (a b : Fin n) : (finRotate n).SameCycle a b := by
  have hn : n ≠ 0 := fun h0 ↦ by subst h0; exact a.elim0
  exact (orbitCount_le_one_iff.mp (by simp [orbitCount_finRotate, hn] :
    orbitCount (finRotate n) ≤ 1)) a b

/-- Every finite simple graph admits a rotation system `ρ : Perm H.Dart`. -/
theorem exists_isGraphRotation {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ ρ : Perm H.Dart, IsGraphRotation H ρ := by
  classical
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let e : H.Dart ≃ Σ v : V, {d : H.Dart // d.fst = v} :=
    (Equiv.sigmaFiberEquiv (fun d : H.Dart ↦ d.fst)).symm
  let eqv (v : V) : {d : H.Dart // d.fst = v} ≃ Fin (Nat.card {d : H.Dart // d.fst = v}) :=
    Finite.equivFin _
  let σ (v : V) : Perm {d : H.Dart // d.fst = v} :=
    (eqv v).symm.permCongr (finRotate (Nat.card {d : H.Dart // d.fst = v}))
  let τ : Perm (Σ v : V, {d : H.Dart // d.fst = v}) := Equiv.Perm.sigmaCongrRight σ
  refine ⟨e.symm.permCongr τ, fun d₁ d₂ ↦ ?_⟩
  rw [sameCycle_permCongr_iff]; simp only [Equiv.symm_symm]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((τ ^ k) (e d₁)).1 = (e d₁).1 := by
      rw [show τ = Equiv.Perm.sigmaCongrRight σ from rfl, sigmaCongrRight_zpow]; rfl
    change (τ ^ k) (e d₁) = e d₂ at hk; rw [hk] at h1; exact h1.symm
  · intro hfst
    rcases d₁ with ⟨⟨u₁, v₁⟩, hadj₁⟩; rcases d₂ with ⟨⟨u₂, v₂⟩, hadj₂⟩
    dsimp only at hfst; subst hfst
    let x₁ : {d : H.Dart // d.fst = u₁} := ⟨⟨(u₁, v₁), hadj₁⟩, rfl⟩
    let x₂ : {d : H.Dart // d.fst = u₁} := ⟨⟨(u₁, v₂), hadj₂⟩, rfl⟩
    obtain ⟨k, hk⟩ := finRotate_sameCycle _ (eqv u₁ x₁) (eqv u₁ x₂)
    refine ⟨k, ?_⟩
    change (Equiv.Perm.sigmaCongrRight σ ^ k) ⟨u₁, x₁⟩ = ⟨u₁, x₂⟩
    rw [sigmaCongrRight_zpow]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (((eqv u₁).symm.permCongr (finRotate _)) ^ k) x₁ = x₂
    rw [← permCongr_zpow']
    simpa [Equiv.permCongr_apply] using congrArg (eqv u₁).symm hk

end PermHelpers

/-! ### Permutation-Pair Genus, Rotation Genus, and Graph Genus -/

section PermGenus

private noncomputable def permGenus {X : Type*} [Finite X] (ρ α : Perm X) : ℕ :=
  ((2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) : ℤ) -
    @dartEulerChar X (Fintype.ofFinite X) ρ α) / 2).toNat

private lemma two_mul_permGenus {X : Type*} [Fintype X] (ρ α : Perm X) :
    2 * (permGenus ρ α : ℤ) =
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) : ℤ) -
        dartEulerChar ρ α := by
  unfold permGenus
  have hinst : Fintype.ofFinite X = ‹Fintype X› := Subsingleton.elim _ _
  rw [hinst]
  obtain ⟨k, hk⟩ := even_dartEulerChar ρ α
  have hle := dartEulerChar_le_two_mul_orbits ρ α
  omega

private lemma permGenus_eq_of_eq {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y}
    (hχ : dartEulerChar ρ₁ α₁ = dartEulerChar ρ₂ α₂)
    (hc : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) Y)) :
    permGenus ρ₁ α₁ = permGenus ρ₂ α₂ := by
  have h1 := two_mul_permGenus ρ₁ α₁; have h2 := two_mul_permGenus ρ₂ α₂; omega

private lemma permGenus_le_of_le {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y}
    (h : 2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X) : ℤ) -
        dartEulerChar ρ₁ α₁ ≤
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) Y) : ℤ) -
        dartEulerChar ρ₂ α₂) :
    permGenus ρ₁ α₁ ≤ permGenus ρ₂ α₂ := by
  have h1 := two_mul_permGenus ρ₁ α₁; have h2 := two_mul_permGenus ρ₂ α₂; omega

private lemma orbitRel_closure_le {X Y : Type*} {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y}
    (f : X → Y) (hρ : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (ρ₁ x)) (f x))
    (hα : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (α₁ x)) (f x)) :
    ∀ g ∈ Subgroup.closure ({ρ₁, α₁} : Set (Perm X)),
      ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (g x)) (f x) := fun g hg ↦ by
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm Y))
  refine Subgroup.closure_induction ?_ (fun _ ↦ ⟨1, rfl⟩)
    (fun a b _ _ ha hb x ↦ (orbitRel H₂ Y).trans (ha (b x)) (hb x))
    (fun a _ ha x ↦ by
      have h := ha (a⁻¹ x); simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact (orbitRel H₂ Y).symm h) hg
  rintro t (ht | ht) x
  · rw [ht]; exact hρ x
  · rw [Set.mem_singleton_iff.mp ht]; exact hα x

private lemma card_orbitRelQuotient_permCongr {X Y : Type*} (e : X ≃ Y) (ρ α : Perm X) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {e.permCongr ρ, e.permCongr α}) Y) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) := by
  let G₁ := Subgroup.closure ({ρ, α} : Set (Perm X))
  let G₂ := Subgroup.closure ({e.permCongr ρ, e.permCongr α} : Set (Perm Y))
  have h1 := orbitRel_closure_le (ρ₁ := ρ) (α₁ := α) (ρ₂ := e.permCongr ρ) (α₂ := e.permCongr α)
    e (fun x ↦ ⟨⟨e.permCongr ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun x ↦ ⟨⟨e.permCongr α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
  have h2 := orbitRel_closure_le (ρ₁ := e.permCongr ρ) (α₁ := e.permCongr α) (ρ₂ := ρ) (α₂ := α)
    e.symm (fun y ↦ ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun y ↦ ⟨⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
  let φ : orbitRel.Quotient G₁ X ≃ orbitRel.Quotient G₂ Y :=
    { toFun := Quotient.lift (fun x ↦ Quotient.mk'' (e x)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
        Quotient.sound (h ▸ h1 g hg _)
      invFun := Quotient.lift (fun y ↦ Quotient.mk'' (e.symm y)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
        Quotient.sound (h ▸ h2 g hg _)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp }
  exact Nat.card_congr φ.symm

private lemma permGenus_permCongr {X Y : Type*} [Finite X] [Finite Y]
    (e : X ≃ Y) (ρ α : Perm X) :
    permGenus (e.permCongr ρ) (e.permCongr α) = permGenus ρ α := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  exact permGenus_eq_of_eq (dartEulerChar_permCongr e ρ α)
    (card_orbitRelQuotient_permCongr e ρ α)

/-- The **combinatorial genus** of a permutation `ρ : Perm H.Dart` on a finite simple graph `H`,
defined from the dart Euler characteristic `V - E + F` and the number of connected components of
`⟨ρ, dartSymmPerm H⟩` via `2 * numComponents - dartEulerChar = 2 * rotationGenus`. -/
noncomputable def rotationGenus {V : Type*} [Finite V] (H : SimpleGraph V)
    (ρ : Perm H.Dart) : ℕ :=
  @permGenus H.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective) ρ (dartSymmPerm H)

private lemma rotationGenus_eq_permGenus {V : Type*} [Finite V] (H : SimpleGraph V)
    [Finite H.Dart] (ρ : Perm H.Dart) :
    rotationGenus H ρ = permGenus ρ (dartSymmPerm H) := by unfold rotationGenus; congr 1

/-- Fundamental Euler–Poincaré identity for `SimpleGraph.rotationGenus`:
`2 * rotationGenus H ρ = 2 * numComponents - dartEulerChar ρ (dartSymmPerm H)`. -/
theorem two_mul_rotationGenus {V : Type*} [Finite V] (H : SimpleGraph V)
    [Fintype H.Dart] (ρ : Perm H.Dart) :
    2 * (rotationGenus H ρ : ℤ) =
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm H}) H.Dart) : ℤ) -
        dartEulerChar ρ (dartSymmPerm H) := by
  rw [rotationGenus_eq_permGenus]; exact two_mul_permGenus ρ (dartSymmPerm H)

/-- The **orientable combinatorial genus** of a finite simple graph `H` (`SimpleGraph.graphGenus`),
defined as the minimum of `rotationGenus H ρ` over all graph rotation systems `ρ` on `H`. -/
noncomputable def graphGenus {V : Type*} [Finite V] (H : SimpleGraph V) : ℕ :=
  sInf {g : ℕ | ∃ ρ : Perm H.Dart, IsGraphRotation H ρ ∧ rotationGenus H ρ = g}

/-- Every rotation system on `H` yields an upper bound on `H.graphGenus`. -/
theorem graphGenus_le_rotationGenus {V : Type*} [Finite V] {H : SimpleGraph V}
    {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) :
    H.graphGenus ≤ rotationGenus H ρ := Nat.sInf_le ⟨ρ, hρ, rfl⟩

/-- Every finite simple graph admits an optimal rotation system realizing `H.graphGenus`. -/
theorem exists_isGraphRotation_rotationGenus_eq_graphGenus {V : Type*} [Finite V]
    (H : SimpleGraph V) :
    ∃ ρ : Perm H.Dart, IsGraphRotation H ρ ∧ rotationGenus H ρ = H.graphGenus := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isGraphRotation H
  exact Nat.sInf_mem (s := {g : ℕ | ∃ ρ, IsGraphRotation H ρ ∧ rotationGenus H ρ = g})
    ⟨rotationGenus H ρ₀, ρ₀, hρ₀, rfl⟩

/-- On a connected graph, the monodromy group `⟨ρ, dartSymmPerm H⟩` of any rotation system `ρ`
acts pretransitively on `H.Dart`. -/
theorem isPretransitive_closure_of_connected {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) :
    IsPretransitive (Subgroup.closure ({ρ, dartSymmPerm H} : Set (Perm H.Dart))) H.Dart := by
  let G := Subgroup.closure ({ρ, dartSymmPerm H} : Set (Perm H.Dart))
  have hρ_mem : ρ ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα_mem : dartSymmPerm H ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hwalk : ∀ {u v : V} (p : H.Walk u v) (d₁ d₂ : H.Dart),
      d₁.fst = u → d₂.fst = v → ∃ g : G, g • d₁ = d₂ := by
    intro u v p
    induction p with
    | nil =>
      intro d₁ d₂ h₁ h₂
      obtain ⟨k, hk⟩ := (hρ d₁ d₂).mpr (h₁.trans h₂.symm)
      exact ⟨⟨ρ ^ k, zpow_mem hρ_mem k⟩, hk⟩
    | @cons a b c hab q ih =>
      intro d₁ d₂ h₁ h₂
      obtain ⟨k, hk⟩ := (hρ d₁ ⟨(a, b), hab⟩).mpr h₁
      obtain ⟨g₂, hg₂⟩ := ih ⟨(b, a), hab.symm⟩ d₂ rfl h₂
      refine ⟨g₂ * ⟨dartSymmPerm H, hα_mem⟩ * ⟨ρ ^ k, zpow_mem hρ_mem k⟩, ?_⟩
      change g₂.val (dartSymmPerm H ((ρ ^ k) d₁)) = d₂; rw [hk]; exact hg₂
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst
  exact hwalk p d₁ d₂ rfl rfl

end PermGenus

/-! ### Isomorphisms and disjoint sums of permutation pairs -/

section IsoAndSum

private def Iso.dartEquiv {W V : Type*} {H₁ : SimpleGraph W} {H₂ : SimpleGraph V}
    (e : H₁ ≃g H₂) : H₁.Dart ≃ H₂.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (by simp)
  right_inv d := Dart.ext _ _ (by simp)

private lemma Iso.graphGenus_le {W V : Type*} [Finite W] [Finite V]
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph V} (e : H₁ ≃g H₂) :
    H₂.graphGenus ≤ H₁.graphGenus := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus H₁
  have _ : Finite H₁.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite H₂.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hrot : IsGraphRotation H₂ (e.dartEquiv.permCongr ρ) := fun d₁ d₂ ↦ by
    rw [sameCycle_permCongr_iff, hρ]; exact e.symm.injective.eq_iff
  have hsymm : e.dartEquiv.permCongr (dartSymmPerm H₁) = dartSymmPerm H₂ :=
    Equiv.ext fun d ↦ Dart.ext _ _ (Prod.ext
      (by simp [Equiv.permCongr_apply, Iso.dartEquiv])
      (by simp [Equiv.permCongr_apply, Iso.dartEquiv]))
  have hrg : rotationGenus H₂ (e.dartEquiv.permCongr ρ) = rotationGenus H₁ ρ := by
    rw [rotationGenus_eq_permGenus, rotationGenus_eq_permGenus, ← hsymm]
    exact permGenus_permCongr e.dartEquiv ρ (dartSymmPerm H₁)
  exact (graphGenus_le_rotationGenus hrot).trans (by rw [hrg, hgen])

/-- Orientable combinatorial genus is invariant under graph isomorphism. -/
theorem Iso.graphGenus_eq {W V : Type*} [Finite W] [Finite V]
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph V} (e : H₁ ≃g H₂) :
    H₁.graphGenus = H₂.graphGenus :=
  le_antisymm e.symm.graphGenus_le e.graphGenus_le

private lemma card_quotient_sum_of_split {X₁ X₂ : Type*} [Finite X₁] [Finite X₂]
    (s : Setoid (X₁ ⊕ X₂)) (s₁ : Setoid X₁) (s₂ : Setoid X₂)
    (hL : ∀ a b, s.r (Sum.inl a) (Sum.inl b) ↔ s₁.r a b)
    (hR : ∀ a b, s.r (Sum.inr a) (Sum.inr b) ↔ s₂.r a b)
    (hLR : ∀ a b, ¬ s.r (Sum.inl a) (Sum.inr b)) :
    Nat.card (Quotient s) = Nat.card (Quotient s₁) + Nat.card (Quotient s₂) := by
  let φ : Quotient s₁ ⊕ Quotient s₂ → Quotient s :=
    Sum.elim (Quotient.map Sum.inl fun _ _ h ↦ (hL _ _).mpr h)
      (Quotient.map Sum.inr fun _ _ h ↦ (hR _ _).mpr h)
  have hbij : Function.Bijective φ := ⟨?_, fun q ↦ by
    obtain ⟨x | x, rfl⟩ := Quotient.exists_rep q
    · exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ x), rfl⟩⟩
  · rw [← Nat.card_sum]; exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  · rintro (q₁ | q₁) (q₂ | q₂) h
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact congrArg Sum.inl (Quotient.sound ((hL a b).mp (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact (hLR a b (Quotient.exact h)).elim
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact (hLR b a (s.symm (Quotient.exact h))).elim
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact congrArg Sum.inr (Quotient.sound ((hR a b).mp (Quotient.exact h)))

private lemma lift_sumCongr_aux {X₀ Y : Type*} {ρ₀ α₀ : Perm X₀} {ρ α : Perm Y}
    (f : X₀ → Y) (hρ : ∀ x, ρ (f x) = f (ρ₀ x)) (hα : ∀ x, α (f x) = f (α₀ x)) :
    ∀ g₀ ∈ Subgroup.closure ({ρ₀, α₀} : Set (Perm X₀)),
      ∃ g ∈ Subgroup.closure ({ρ, α} : Set (Perm Y)), ∀ x, g (f x) = f (g₀ x) := by
  let G := Subgroup.closure ({ρ, α} : Set (Perm Y))
  intro g₀ hg₀
  refine Subgroup.closure_induction ?_ ⟨1, G.one_mem, fun _ ↦ rfl⟩
    (fun _ _ _ _ ⟨g, hg, hgx⟩ ⟨h, hh, hhx⟩ ↦ ⟨g * h, G.mul_mem hg hh, fun x ↦ by simp [hhx, hgx]⟩)
    (fun a _ ⟨g, hg, hgx⟩ ↦ ⟨g⁻¹, G.inv_mem hg, fun x ↦ by
      have h1 := hgx (a⁻¹ x); simp at h1; simpa using congrArg (g⁻¹ : Perm _) h1.symm⟩) hg₀
  rintro t (ht | ht)
  · exact ⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _), fun x ↦ ht ▸ hρ x⟩
  · exact ⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl),
      fun x ↦ (Set.mem_singleton_iff.mp ht) ▸ hα x⟩

private lemma card_orbitRelQuotient_sumCongr {X₁ X₂ : Type*} [Finite X₁] [Finite X₂]
    (ρ₁ α₁ : Perm X₁) (ρ₂ α₂ : Perm X₂) :
    Nat.card (orbitRel.Quotient
      (Subgroup.closure {Equiv.Perm.sumCongr ρ₁ ρ₂, Equiv.Perm.sumCongr α₁ α₂}) (X₁ ⊕ X₂)) =
    Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X₁) +
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) X₂) := by
  let G := Subgroup.closure ({Equiv.Perm.sumCongr ρ₁ ρ₂, Equiv.Perm.sumCongr α₁ α₂} :
    Set (Perm (X₁ ⊕ X₂)))
  let G₁ := Subgroup.closure ({ρ₁, α₁} : Set (Perm X₁))
  let G₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm X₂))
  have hG_decomp : ∀ g ∈ G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = Equiv.Perm.sumCongr g₁ g₂ := fun g hg ↦ by
    refine Subgroup.closure_induction ?_
      ⟨1, G₁.one_mem, 1, G₂.one_mem, Equiv.ext fun x ↦ by cases x <;> rfl⟩
      (fun _ _ _ _ ⟨a₁, ha₁, a₂, ha₂, h1⟩ ⟨b₁, hb₁, b₂, hb₂, h2⟩ ↦
        ⟨a₁ * b₁, G₁.mul_mem ha₁ hb₁, a₂ * b₂, G₂.mul_mem ha₂ hb₂,
          h1 ▸ h2 ▸ Equiv.ext fun x ↦ by cases x <;> rfl⟩)
      (fun _ _ ⟨a₁, ha₁, a₂, ha₂, h1⟩ ↦
        ⟨a₁⁻¹, G₁.inv_mem ha₁, a₂⁻¹, G₂.inv_mem ha₂,
          h1 ▸ Equiv.ext fun x ↦ by cases x <;> rfl⟩) hg
    rintro x (hx | hx)
    · exact ⟨ρ₁, Subgroup.subset_closure (Set.mem_insert _ _),
        ρ₂, Subgroup.subset_closure (Set.mem_insert _ _), hx⟩
    · exact ⟨α₁, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl),
        α₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), Set.mem_singleton_iff.mp hx⟩
  refine card_quotient_sum_of_split (orbitRel G (X₁ ⊕ X₂)) (orbitRel G₁ X₁) (orbitRel G₂ X₂)
    (fun x y ↦ ⟨fun ⟨⟨g, hg⟩, hgy⟩ ↦ by
        obtain ⟨g₁, hg₁, _, _, rfl⟩ := hG_decomp g hg; exact ⟨⟨g₁, hg₁⟩, Sum.inl.inj hgy⟩,
      fun ⟨⟨g₁, hg₁⟩, hgy⟩ ↦ by
        obtain ⟨g, hg, hgx⟩ := lift_sumCongr_aux (ρ := Equiv.Perm.sumCongr ρ₁ ρ₂)
          (α := Equiv.Perm.sumCongr α₁ α₂) Sum.inl (fun _ ↦ rfl) (fun _ ↦ rfl) g₁ hg₁
        exact ⟨⟨g, hg⟩, by change g (Sum.inl y) = Sum.inl x; rw [hgx]; exact congrArg Sum.inl hgy⟩⟩)
    (fun x y ↦ ⟨fun ⟨⟨g, hg⟩, hgy⟩ ↦ by
        obtain ⟨_, _, g₂, hg₂, rfl⟩ := hG_decomp g hg; exact ⟨⟨g₂, hg₂⟩, Sum.inr.inj hgy⟩,
      fun ⟨⟨g₂, hg₂⟩, hgy⟩ ↦ by
        obtain ⟨g, hg, hgx⟩ := lift_sumCongr_aux (ρ := Equiv.Perm.sumCongr ρ₁ ρ₂)
          (α := Equiv.Perm.sumCongr α₁ α₂) Sum.inr (fun _ ↦ rfl) (fun _ ↦ rfl) g₂ hg₂
        exact ⟨⟨g, hg⟩, by change g (Sum.inr y) = Sum.inr x; rw [hgx]; exact congrArg Sum.inr hgy⟩⟩)
    (fun x y ⟨⟨g, hg⟩, hgy⟩ ↦ by
      obtain ⟨_, _, g₂, _, rfl⟩ := hG_decomp g hg; exact Sum.inr_ne_inl hgy)

private lemma permGenus_sumCongr {X₁ X₂ : Type*} [Finite X₁] [Finite X₂]
    (ρ₁ α₁ : Perm X₁) (ρ₂ α₂ : Perm X₂) :
    permGenus (Equiv.Perm.sumCongr ρ₁ ρ₂) (Equiv.Perm.sumCongr α₁ α₂) =
      permGenus ρ₁ α₁ + permGenus ρ₂ α₂ := by
  classical
  let _ : Fintype X₁ := Fintype.ofFinite X₁; let _ : Fintype X₂ := Fintype.ofFinite X₂
  have hmul : Equiv.Perm.sumCongr α₁ α₂ * Equiv.Perm.sumCongr ρ₁ ρ₂ =
      Equiv.Perm.sumCongr (α₁ * ρ₁) (α₂ * ρ₂) := Equiv.ext fun x ↦ by cases x <;> rfl
  have hχ : dartEulerChar (Equiv.Perm.sumCongr ρ₁ ρ₂) (Equiv.Perm.sumCongr α₁ α₂) =
      dartEulerChar ρ₁ α₁ + dartEulerChar ρ₂ α₂ := by
    rw [dartEulerChar_eq_sum_sub_card, dartEulerChar_eq_sum_sub_card,
      dartEulerChar_eq_sum_sub_card, hmul, orbitCount_sumCongr, orbitCount_sumCongr,
      orbitCount_sumCongr, Fintype.card_sum]; push_cast; ring
  have hc := card_orbitRelQuotient_sumCongr ρ₁ α₁ ρ₂ α₂
  have h0 := two_mul_permGenus (Equiv.Perm.sumCongr ρ₁ ρ₂) (Equiv.Perm.sumCongr α₁ α₂)
  have h1 := two_mul_permGenus ρ₁ α₁; have h2 := two_mul_permGenus ρ₂ α₂; omega

end IsoAndSum

/-! ### Edge Deletion, Fixed-Point Splicing, Contraction, and Minor Monotonicity -/

section MinorMonotonicity

private lemma permGenus_unit_one : permGenus (1 : Perm Unit) 1 = 0 := by
  have h1 := two_mul_permGenus (1 : Perm Unit) 1
  have horb : Nat.card (orbitRel.Quotient (Subgroup.closure {(1 : Perm Unit), 1}) Unit) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one _ Unit _ _ ⟨()⟩
      ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  have hχ : dartEulerChar (1 : Perm Unit) 1 = 2 := by
    rw [dartEulerChar_one_right, orbitCount_one, show Nat.card Unit = 1 from Nat.card_unique]
    norm_num
  rw [horb, hχ] at h1; omega

private lemma exists_pow_eq_of_sameCycle {X : Type*} [Finite X] {ρ : Perm X} {a b : X}
    (h : ρ.SameCycle a b) : ∃ m : ℕ, (ρ ^ m) a = b := by
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < orderOf ρ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  refine ⟨(k % (orderOf ρ : ℤ)).toNat, ?_⟩
  have hmod : ((k % (orderOf ρ : ℤ)).toNat : ℤ) = k % (orderOf ρ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  rw [← zpow_natCast, hmod, zpow_mod_orderOf]; exact hk

private lemma permGenus_deleteInvolution_le {X : Type*} [Finite X] [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) (x : X) :
    permGenus ρ (deleteInvolution α x) ≤ permGenus ρ α := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  by_cases hx : α x = x
  · rw [deleteInvolution_of_apply_eq_self hx]
  let α' := deleteInvolution α x
  let H := Subgroup.closure ({ρ, α} : Set (Perm X))
  let H' := Subgroup.closure ({ρ, α'} : Set (Perm X))
  have hH'_le := orbitRel_closure_le (ρ₁ := ρ) (α₁ := α') (ρ₂ := ρ) (α₂ := α) id
    (fun _ ↦ ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    (fun y ↦ by
      by_cases h1 : y = x; · rw [h1]; exact ⟨1, by simp [α']⟩
      · by_cases h2 : y = α x; · rw [h2]; exact ⟨1, by simp [α', hα]⟩
        · exact ⟨⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩,
            (deleteInvolution_apply_of_ne hα h1 h2).symm⟩)
  let q : orbitRel.Quotient H' X → orbitRel.Quotient H X :=
    Quotient.lift Quotient.mk'' fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hH'_le g hg _)
  let mx : orbitRel.Quotient H' X := Quotient.mk'' x
  let mαx : orbitRel.Quotient H' X := Quotient.mk'' (α x)
  have hH_split : ∀ g ∈ H, ∀ y : X,
      (Quotient.mk'' (g y) : orbitRel.Quotient H' X) = Quotient.mk'' y ∨
        ((Quotient.mk'' y = mx ∨ Quotient.mk'' y = mαx) ∧
         (Quotient.mk'' (g y) = mx ∨ Quotient.mk'' (g y) = mαx)) := fun g hg ↦ by
    refine Subgroup.closure_induction ?_ (fun _ ↦ Or.inl rfl)
      (fun a b _ _ ha hb y ↦ by
        rcases hb y with hb1 | ⟨hb1, hb2⟩
        · rcases ha (b y) with ha1 | ⟨ha1, ha2⟩
          · exact Or.inl (ha1.trans hb1)
          · exact Or.inr ⟨hb1 ▸ ha1, ha2⟩
        · rcases ha (b y) with ha1 | ⟨_, ha2⟩
          · exact Or.inr ⟨hb1, ha1 ▸ hb2⟩
          · exact Or.inr ⟨hb1, ha2⟩)
      (fun a _ ha y ↦ by
        rcases ha (a⁻¹ y) with h1 | ⟨h1, h2⟩
        · simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h1; exact Or.inl h1.symm
        · simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h2; exact Or.inr ⟨h2, h1⟩) hg
    rintro t (ht | ht) y
    · rw [ht]
      exact Or.inl (Quotient.sound ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp ht]
      by_cases hyx : y = x
      · rw [hyx]; exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
      · by_cases hyα : y = α x
        · rw [hyα]; exact Or.inr ⟨Or.inr rfl, Or.inl (by simp [mx, hα x])⟩
        · exact Or.inl (Quotient.sound ⟨⟨α', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩,
            deleteInvolution_apply_of_ne hα hyx hyα⟩)
  by_cases hbridge : mx = mαx
  · have hq_inj : Function.Injective q := fun c₁ c₂ hq ↦
      Quotient.inductionOn c₁ (fun y₁ ↦ Quotient.inductionOn c₂ (fun y₂ hq ↦ by
        obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hq; have hgy' : g y₂ = y₁ := hgy
        rcases hH_split g hg y₂ with h1 | ⟨h1, h2⟩
        · exact hgy' ▸ h1
        · rw [hgy'] at h2; rw [← hbridge] at h1 h2
          exact (h2.elim id id).trans (h1.elim id id).symm)) hq
    have hc := Nat.card_le_card_of_injective q hq_inj
    have hχ : dartEulerChar ρ α ≤ dartEulerChar ρ α' := by
      by_cases hsc : (α * ρ).SameCycle x (α x)
      · rw [dartEulerChar_delete_of_sameCycle_face hx hsc]; omega
      · rw [dartEulerChar_delete_of_not_sameCycle_face hsc]
    exact permGenus_le_of_le (show 2 * (Nat.card (orbitRel.Quotient H' X) : ℤ) -
      dartEulerChar ρ α' ≤ 2 * (Nat.card (orbitRel.Quotient H X) : ℤ) - dartEulerChar ρ α by omega)
  · let ψ : orbitRel.Quotient H' X → orbitRel.Quotient H X ⊕ Unit :=
      fun c ↦ if c = mαx then Sum.inr () else Sum.inl (q c)
    have hψ_inj : Function.Injective ψ := fun c₁ c₂ hψ ↦ by
      by_cases h1 : c₁ = mαx <;> by_cases h2 : c₂ = mαx
      · exact h1.trans h2.symm
      · simp [ψ, h1, h2] at hψ
      · simp [ψ, h1, h2] at hψ
      · simp only [ψ, h1, h2, ↓reduceIte, Sum.inl.injEq] at hψ
        refine Quotient.inductionOn c₁ (fun y₁ h1 ↦
          Quotient.inductionOn c₂ (fun y₂ h2 hψ ↦ ?_) h2) h1 hψ
        obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hψ; have hgy' : g y₂ = y₁ := hgy
        rcases hH_split g hg y₂ with heq | ⟨ha, hb⟩
        · exact hgy' ▸ heq
        · rw [hgy'] at hb; exact (hb.resolve_right h1).trans (ha.resolve_right h2).symm
    have hc : Nat.card (orbitRel.Quotient H' X) ≤ Nat.card (orbitRel.Quotient H X) + 1 := by
      have hle := Nat.card_le_card_of_injective ψ hψ_inj
      rwa [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique] at hle
    let O : Set X := {y : X | (Quotient.mk'' y : orbitRel.Quotient H' X) = mx}
    have hαxO : α x ∉ O := fun h ↦ hbridge h.symm
    have hρO : ∀ {y : X}, y ∈ O → ρ y ∈ O := fun {y} hy ↦
      (Quotient.sound ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩ :
        (Quotient.mk'' (ρ y) : orbitRel.Quotient H' X) = Quotient.mk'' y).trans hy
    have hex : ∃ n : ℕ, ((α * ρ) ^ n) x ∉ O := by
      by_contra hall; push Not at hall
      have hpos : 0 < orderOf (α * ρ) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
      have hstep : (α * ρ) (((α * ρ) ^ (orderOf (α * ρ) - 1)) x) = x := by
        change ((α * ρ) * (α * ρ) ^ (orderOf (α * ρ) - 1)) x = x
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Perm.one_apply]
      have hρw : ρ (((α * ρ) ^ (orderOf (α * ρ) - 1)) x) = α x := by
        simpa [hα _] using congrArg α hstep
      exact hαxO (hρw ▸ hρO (hall _))
    let n := Nat.find hex
    have hn_not : ((α * ρ) ^ n) x ∉ O := Nat.find_spec hex
    have hn_ne : n ≠ 0 := fun h0 ↦ hn_not (by rw [h0, pow_zero, Perm.one_apply]; exact rfl)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hzO : ((α * ρ) ^ k) x ∈ O :=
      by_contra fun hz ↦ Nat.find_min hex (show k < Nat.find hex by change k < n; omega) hz
    have hρz : ρ (((α * ρ) ^ k) x) = x := by
      by_contra hne_x
      have hstep : (α * ρ) (((α * ρ) ^ k) x) = α' (ρ (((α * ρ) ^ k) x)) :=
        (deleteInvolution_apply_of_ne hα hne_x (fun h ↦ hαxO (h ▸ hρO hzO))).symm
      refine hn_not (by rw [hk, pow_succ', Perm.mul_apply, hstep]; exact
        (Quotient.sound ⟨⟨α', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩ :
          (Quotient.mk'' _ : orbitRel.Quotient H' X) = Quotient.mk'' _).trans (hρO hzO))
    have hχ : dartEulerChar ρ α' = dartEulerChar ρ α + 2 :=
      dartEulerChar_delete_of_sameCycle_face hx
        ⟨(n : ℤ), by rw [zpow_natCast, hk, pow_succ', Perm.mul_apply, Perm.mul_apply, hρz]⟩
    exact permGenus_le_of_le (show 2 * (Nat.card (orbitRel.Quotient H' X) : ℤ) -
      dartEulerChar ρ α' ≤ 2 * (Nat.card (orbitRel.Quotient H X) : ℤ) - dartEulerChar ρ α by omega)

private lemma permGenus_splice_fixed_le {X : Type*} [Finite X] [DecidableEq X]
    {ρ α : Perm X} {x : X} (hx : α x = x) :
    let X' := {y : X // y ≠ x}
    let ρs := Equiv.swap x (ρ x) * ρ
    have hfix_ρs : ρs x = x := by simp [ρs]
    let ρ' : Perm X' := ρs.subtypePerm (fun y ↦ not_congr
      ⟨fun h ↦ ρs.injective (h.trans hfix_ρs.symm), fun h ↦ h ▸ hfix_ρs⟩)
    let α' : Perm X' := α.subtypePerm (fun y ↦ not_congr
      ⟨fun h ↦ α.injective (h.trans hx.symm), fun h ↦ h ▸ hx⟩)
    (∀ a b : X', ρ'.SameCycle a b ↔ ρ.SameCycle a.val b.val) ∧ permGenus ρ' α' ≤ permGenus ρ α := by
  let _ : Fintype X := Fintype.ofFinite X
  intro X' ρs hfix_ρs ρ' α'
  have hρs_ne : ∀ y : X, y ≠ x → ρs y = if ρ y = x then ρ x else ρ y := fun y hy ↦ by
    change Equiv.swap x (ρ x) (ρ y) = _
    split_ifs with h
    · rw [h, Equiv.swap_apply_left]
    · exact Equiv.swap_apply_of_ne_of_ne h fun h' ↦ hy (ρ.injective h')
  have hsc : ∀ a b : X', ρ'.SameCycle a b ↔ ρ.SameCycle a.val b.val := by
    have hstep_fwd : ∀ a : X', ρ.SameCycle a.val (ρ' a).val := fun a ↦ by
      change ρ.SameCycle a.val (ρs a.val); rw [hρs_ne a.val a.property]
      split_ifs with h1
      · exact ⟨2, by rw [zpow_two, Perm.mul_apply, h1]⟩
      · exact ⟨1, rfl⟩
    have hfwd : ∀ (k : ℤ) (a : X'), ρ.SameCycle a.val ((ρ' ^ k) a).val := fun k ↦
      Int.induction_on k (fun _ ↦ SameCycle.refl _ _)
        (fun _ ih a ↦ by rw [zpow_add, zpow_one, Perm.mul_apply]; exact (hstep_fwd a).trans (ih _))
        (fun _ ih a ↦ by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hinv := (hstep_fwd (ρ'⁻¹ a)).symm; simp at hinv; exact hinv.trans (ih _))
    have hbwd : ∀ (k : ℕ) (a b : X'), (ρ ^ k) a.val = b.val → ρ'.SameCycle a b := fun k ↦ by
      induction k using Nat.strong_induction_on with | _ k ih =>
      intro a b hk
      cases k with
      | zero => exact Subtype.ext (by simpa using hk) ▸ SameCycle.refl _ _
      | succ m =>
        by_cases h1 : ρ a.val = x
        · cases m with
          | zero => exact (b.property (by simpa [h1] using hk.symm)).elim
          | succ j =>
            have hρa : (ρ' a).val = ρ x := by
                change ρs a.val = ρ x; rw [hρs_ne a.val a.property]; simp [h1]
            have hj : (ρ ^ j) (ρ (ρ a.val)) = b.val := by simpa [pow_succ, Perm.mul_apply] using hk
            rw [h1, ← hρa] at hj
            exact sameCycle_apply_left.mp (ih j (by omega) (ρ' a) b hj)
        · have hρa : (ρ' a).val = ρ a.val := by
            change ρs a.val = ρ a.val; rw [hρs_ne a.val a.property]; simp [h1]
          have hm : (ρ ^ m) (ρ' a).val = b.val := by
            rw [hρa]; simpa [pow_succ, Perm.mul_apply] using hk
          exact sameCycle_apply_left.mp (ih m (Nat.lt_succ_self m) (ρ' a) b hm)
    intro a b
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hfwd k a, fun h ↦ by
      obtain ⟨m, hm⟩ := exists_pow_eq_of_sameCycle h; exact hbwd m a b hm⟩
  refine ⟨hsc, ?_⟩
  let e : X ≃ X' ⊕ Unit :=
    { toFun := fun y ↦ if h : y = x then Sum.inr () else Sum.inl ⟨y, h⟩
      invFun := Sum.elim Subtype.val (fun _ ↦ x)
      left_inv := fun y ↦ by by_cases h : y = x <;> simp [h]
      right_inv := fun z ↦ by rcases z with ⟨y, hy⟩ | ⟨⟩; · simp [hy]
                              · simp }
  have hρ_sum : e.permCongr ρs = Equiv.Perm.sumCongr ρ' 1 := Equiv.ext fun z ↦ by
    rcases z with ⟨y, hy⟩ | ⟨⟩
    · have hne : ρs y ≠ x := fun h ↦ hy (ρs.injective (h.trans hfix_ρs.symm))
      simp [e, Equiv.permCongr_apply, hne]; rfl
    · simp [e, Equiv.permCongr_apply, hfix_ρs]
  have hα_sum : e.permCongr α = Equiv.Perm.sumCongr α' 1 := Equiv.ext fun z ↦ by
    rcases z with ⟨y, hy⟩ | ⟨⟩
    · have hne : α y ≠ x := fun h ↦ hy (α.injective (h.trans hx.symm))
      simp [e, Equiv.permCongr_apply, hne]; rfl
    · simp [e, Equiv.permCongr_apply, hx]
  rw [show permGenus ρ' α' = permGenus ρs α by
    rw [← permGenus_permCongr e ρs α, hρ_sum, hα_sum, permGenus_sumCongr, permGenus_unit_one,
      Nat.add_zero]]
  by_cases hρx : ρ x = x
  · rw [show ρs = ρ from Equiv.ext fun y ↦ by simp [ρs, hρx]]
  have hrot : orbitCount ρs = orbitCount ρ + 1 :=
    orbitCount_swap_mul_of_sameCycle (Ne.symm hρx) ⟨1, rfl⟩
  have hαρ_eq : α * ρs = Equiv.swap x (α (ρ x)) * (α * ρ) := Equiv.ext fun y ↦ by
    change α (Equiv.swap x (ρ x) (ρ y)) = Equiv.swap x (α (ρ x)) (α (ρ y))
    by_cases h1 : ρ y = x
    · rw [h1, Equiv.swap_apply_left, hx, Equiv.swap_apply_left]
    · by_cases h2 : ρ y = ρ x
      · rw [h2, Equiv.swap_apply_right, hx, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (α.injective (h.trans hx.symm)))
            (fun h ↦ h2 (α.injective h))]
  have hface : orbitCount (α * ρs) = orbitCount (α * ρ) + 1 := by
    rw [hαρ_eq]
    exact orbitCount_swap_mul_of_sameCycle
      (fun h ↦ hρx (α.injective (h.symm.trans hx.symm))) ⟨1, rfl⟩
  have hχ : dartEulerChar ρs α = dartEulerChar ρ α + 2 := by
    rw [dartEulerChar_def, dartEulerChar_def, hrot, hface]; omega
  let H := Subgroup.closure ({ρ, α} : Set (Perm X))
  let Hs := Subgroup.closure ({ρs, α} : Set (Perm X))
  let f : X → X := fun y ↦ if y = x then ρ x else y
  have hf_le := orbitRel_closure_le (ρ₁ := ρ) (α₁ := α) (ρ₂ := ρs) (α₂ := α) f
    (fun y ↦ by
      by_cases hy : y = x
      · rw [hy]; simp [f]
      · have hstep : f (ρ y) = ρs y := (hρs_ne y hy).symm
        rw [hstep, show f y = y by simp [f, hy]]
        exact ⟨⟨ρs, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    (fun y ↦ by
      by_cases hy : y = x
      · rw [hy]; simp [f, hx]
      · have hαy : α y ≠ x := fun h ↦ hy (α.injective (h.trans hx.symm))
        simp only [f, hy, hαy, ↓reduceIte]
        exact ⟨⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩)
  let g_surj : orbitRel.Quotient H X ⊕ Unit → orbitRel.Quotient Hs X :=
    Sum.elim (Quotient.lift (fun y ↦ Quotient.mk'' (f y))
      fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hf_le g hg _)) (fun _ ↦ Quotient.mk'' x)
  have hc : Nat.card (orbitRel.Quotient Hs X) ≤ Nat.card (orbitRel.Quotient H X) + 1 := by
    have hle := Nat.card_le_card_of_surjective g_surj fun q ↦ Quotient.inductionOn q fun y ↦ by
      by_cases hy : y = x
      · exact ⟨Sum.inr (), by simp [g_surj, hy]⟩
      · exact ⟨Sum.inl (Quotient.mk'' y), by simp [g_surj, f, hy]⟩
    rwa [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique] at hle
  exact permGenus_le_of_le (show 2 * (Nat.card (orbitRel.Quotient Hs X) : ℤ) -
    dartEulerChar ρs α ≤ 2 * (Nat.card (orbitRel.Quotient H X) : ℤ) - dartEulerChar ρ α by omega)

private lemma exists_restrict_active_of_involutive_aux :
    ∀ (n : ℕ) {X : Type*} [Fintype X] [DecidableEq X] {ρ α : Perm X}
      (hα : Function.Involutive α), Fintype.card {x : X // α x = x} = n →
      ∃ ρA : Perm {x : X // α x ≠ x},
        (∀ a b : {x : X // α x ≠ x}, ρA.SameCycle a b ↔ ρ.SameCycle a.val b.val) ∧
        permGenus ρA (α.subtypePerm (fun y ↦ by rw [hα y]; exact ne_comm)) ≤ permGenus ρ α
  | 0, X, _, _, ρ, α, hα, h0 => by
    have hall : ∀ x : X, α x ≠ x := fun x hx ↦ by
      have hpos : 0 < Fintype.card {y : X // α y = y} := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      omega
    let e : X ≃ {x : X // α x ≠ x} := ⟨fun x ↦ ⟨x, hall x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨e.permCongr ρ, fun a b ↦ sameCycle_permCongr_iff e ρ a b, ?_⟩
    rw [show α.subtypePerm (fun y ↦ by rw [hα y]; exact ne_comm) = e.permCongr α from
      Equiv.ext fun _ ↦ Subtype.ext rfl, permGenus_permCongr]
  | n + 1, X, _, _, ρ, α, hα, hn => by
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {y : X // α y = y})
    let X' := {y : X // y ≠ x}
    let ρs := Equiv.swap x (ρ x) * ρ
    have hfix_ρs : ρs x = x := by simp [ρs]
    let α' : Perm X' := α.subtypePerm (fun y ↦ not_congr
      ⟨fun h ↦ α.injective (h.trans hx.symm), fun h ↦ h ▸ hx⟩)
    have ⟨hsc', hgen'⟩ := permGenus_splice_fixed_le (ρ := ρ) hx
    have hα' : Function.Involutive α' := fun y ↦ Subtype.ext (hα y.val)
    let efix : {y : X' // α' y = y} ⊕ Unit ≃ {y : X // α y = y} :=
      { toFun := Sum.elim (fun y ↦ ⟨y.val.val, congrArg Subtype.val y.property⟩) (fun _ ↦ ⟨x, hx⟩)
        invFun := fun y ↦ if h : y.val =
            x then Sum.inr () else Sum.inl ⟨⟨y.val, h⟩, Subtype.ext y.property⟩
        left_inv := fun z ↦ by
          rcases z with ⟨⟨y, hy⟩, _⟩ | ⟨⟩
          · simp [hy]
          · simp
        right_inv := fun ⟨y, _⟩ ↦ by by_cases h : y = x <;> simp [h] }
    have hcard' : Fintype.card {y : X' // α' y = y} = n := by
      have hc := Fintype.card_congr efix
      rw [Fintype.card_sum, show Fintype.card Unit = 1 from Fintype.card_unique, hn] at hc; omega
    obtain ⟨ρA', hscA', hgenA'⟩ := exists_restrict_active_of_involutive_aux n hα' hcard'
    let eA : {y : X' // α' y ≠ y} ≃ {y : X // α y ≠ y} :=
      ⟨fun z ↦ ⟨z.val.val, fun h ↦ z.property (Subtype.ext h)⟩,
        fun z ↦ ⟨⟨z.val, fun h ↦ z.property (h ▸ hx)⟩, fun h ↦ z.property (congrArg Subtype.val h)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨eA.permCongr ρA', fun a b ↦ by rw [sameCycle_permCongr_iff, hscA', hsc']; rfl, ?_⟩
    rw [show α.subtypePerm (fun y ↦ by rw [hα y]; exact ne_comm) =
        eA.permCongr (α'.subtypePerm (fun y ↦ by rw [hα' y]; exact ne_comm)) from
      Equiv.ext fun _ ↦ Subtype.ext rfl, permGenus_permCongr]
    exact hgenA'.trans hgen'

private lemma permGenus_contract_of_not_sameCycle_le {X : Type*} [Finite X] [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) {x : X} (hx : ¬ ρ.SameCycle x (α x)) :
    permGenus (contractRot ρ α x) (deleteInvolution α x) ≤ permGenus ρ α := by
  let _ : Fintype X := Fintype.ofFinite X
  let ρ₁ := contractRot ρ α x; let α₁ := deleteInvolution α x
  let H := Subgroup.closure ({ρ, α} : Set (Perm X))
  let H₁ := Subgroup.closure ({ρ₁, α₁} : Set (Perm X))
  obtain ⟨k, hk⟩ := sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (ρ.injective.mem_periodicPts (α x)) hx
  have hxα_H₁ : orbitRel H₁ X (α x) x :=
    ⟨⟨ρ₁ ^ k, zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k⟩, by
      simpa [ρ₁, contractRot_def] using hk⟩
  have hswap_H₁ : ∀ y : X, orbitRel H₁ X (Equiv.swap x (α x) y) y := fun y ↦ by
    by_cases h1 : y = x
    · rw [h1, Equiv.swap_apply_left]; exact hxα_H₁
    · by_cases h2 : y = α x
      · rw [h2, Equiv.swap_apply_right]; exact (orbitRel H₁ X).symm hxα_H₁
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h2 := orbitRel_closure_le (ρ₁ := ρ) (α₁ := α) (ρ₂ := ρ₁) (α₂ := α₁) id
    (fun y ↦ (by simp [ρ₁, contractRot_def] : Equiv.swap x (α x) (ρ₁ y) = ρ y) ▸
      (orbitRel H₁ X).trans (hswap_H₁ (ρ₁ y))
        ⟨⟨ρ₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    (fun y ↦ (by simp [α₁, deleteInvolution_def] : Equiv.swap x (α x) (α₁ y) = α y) ▸
      (orbitRel H₁ X).trans (hswap_H₁ (α₁ y))
        ⟨⟨α₁, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩)
  let φ : orbitRel.Quotient H X → orbitRel.Quotient H₁ X :=
    Quotient.lift Quotient.mk'' fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ h2 g hg _)
  have hc : Nat.card (orbitRel.Quotient H₁ X) ≤ Nat.card (orbitRel.Quotient H X) :=
    Nat.card_le_card_of_surjective φ fun q ↦ Quotient.inductionOn q fun y ↦ ⟨Quotient.mk'' y, rfl⟩
  have hχ : dartEulerChar ρ₁ α₁ = dartEulerChar ρ α :=
    dartEulerChar_contract_of_not_sameCycle hα hx
  exact permGenus_le_of_le (show 2 * (Nat.card (orbitRel.Quotient H₁ X) : ℤ) -
    dartEulerChar ρ₁ α₁ ≤ 2 * (Nat.card (orbitRel.Quotient H X) : ℤ) - dartEulerChar ρ α by omega)

private lemma sameCycle_contractRot_of_not_sameCycle {X : Type*} [Finite X] [DecidableEq X]
    {ρ α : Perm X} {x : X} (hx : ¬ ρ.SameCycle x (α x)) (a b : X) :
    (contractRot ρ α x).SameCycle a b ↔
      ρ.SameCycle a b ∨ (ρ.SameCycle a x ∧ ρ.SameCycle b (α x)) ∨
        (ρ.SameCycle a (α x) ∧ ρ.SameCycle b x) := by
  let ρ₁ := contractRot ρ α x
  have hρ₁_def : ρ₁ = Equiv.swap x (α x) * ρ := contractRot_def ρ α x
  have hxα : ρ₁.SameCycle x (α x) := hρ₁_def ▸
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (ρ.injective.mem_periodicPts (α x)) hx
  have hreach_nat : ∀ (m : ℕ) (y : X), (ρ ^ m) y = x ∨ (ρ ^ m) y = α x → ρ₁.SameCycle y x := by
    intro m; induction m with
    | zero =>
      rintro y (rfl | rfl)
      · exact SameCycle.refl _ _
      · exact hxα.symm
    | succ k ih =>
      intro y hy
      have hy' : (ρ ^ k) (ρ y) = x ∨ (ρ ^ k) (ρ y) = α x := by
        simpa [pow_succ, Perm.mul_apply] using hy
      by_cases h1 : ρ y = x
      · exact sameCycle_apply_left.mp ((by rw [hρ₁_def]; simp [h1] : ρ₁ y = α x) ▸ hxα.symm)
      · by_cases h2 : ρ y = α x
        · exact ⟨1, by rw [hρ₁_def]; simp [h2]⟩
        · exact sameCycle_apply_left.mp
            ((by rw [hρ₁_def, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] : ρ₁ y = ρ y) ▸
              ih (ρ y) hy')
  have hreach : ∀ y : X, (ρ.SameCycle y x ∨ ρ.SameCycle y (α x)) → ρ₁.SameCycle y x := by
    rintro y (h | h) <;> obtain ⟨m, hm⟩ := exists_pow_eq_of_sameCycle h
    · exact hreach_nat m y (Or.inl hm)
    · exact hreach_nat m y (Or.inr hm)
  have hout : ∀ y : X, ¬ ρ.SameCycle y x → ¬ ρ.SameCycle y (α x) →
      ∀ k : ℤ, (ρ₁ ^ k) y = (ρ ^ k) y := fun y hnx hnα k ↦ by
    refine Int.induction_on k rfl ?_ ?_
    · intro n ih
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, zpow_add, zpow_one,
        Perm.mul_apply]
      have hsc : ρ.SameCycle y (ρ ((ρ ^ (n : ℤ)) y)) :=
        ⟨1 + (n : ℤ), by rw [zpow_add, zpow_one]; rfl⟩
      rw [hρ₁_def, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (show ρ ((ρ ^ (n : ℤ)) y) ≠ x from fun h ↦ hnx (h ▸ hsc))
        (show ρ ((ρ ^ (n : ℤ)) y) ≠ α x from fun h ↦ hnα (h ▸ hsc))]
    · intro n ih
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      have hsc : ρ.SameCycle y ((ρ ^ (-(n : ℤ))) y) := ⟨-(n : ℤ), rfl⟩
      have hsw : (Equiv.swap x (α x))⁻¹ ((ρ ^ (-(n : ℤ))) y) = (ρ ^ (-(n : ℤ))) y :=
        Equiv.swap_apply_of_ne_of_ne
          (show (ρ ^ (-(n : ℤ))) y ≠ x from fun h ↦ hnx (h ▸ hsc))
          (show (ρ ^ (-(n : ℤ))) y ≠ α x from fun h ↦ hnα (h ▸ hsc))
      rw [hρ₁_def, mul_inv_rev, Perm.mul_apply, hsw]
  by_cases ha : ρ.SameCycle a x ∨ ρ.SameCycle a (α x)
  · constructor
    · intro hab
      by_cases hb : ρ.SameCycle b x ∨ ρ.SameCycle b (α x)
      · rcases ha with hax | haα <;> rcases hb with hbx | hbα
        · exact Or.inl (hax.trans hbx.symm)
        · exact Or.inr (Or.inl ⟨hax, hbα⟩)
        · exact Or.inr (Or.inr ⟨haα, hbx⟩)
        · exact Or.inl (haα.trans hbα.symm)
      · push Not at hb; obtain ⟨k, hk⟩ := hab.symm; rw [hout b hb.1 hb.2 k] at hk
        have hba : ρ.SameCycle b a := ⟨k, hk⟩
        rcases ha with hax | haα
        · exact (hb.1 (hba.trans hax)).elim
        · exact (hb.2 (hba.trans haα)).elim
    · rintro (hab | ⟨hax, hbα⟩ | ⟨haα, hbx⟩)
      · exact (hreach a ha).trans (hreach b (ha.imp (hab.symm.trans) (hab.symm.trans))).symm
      · exact (hreach a (Or.inl hax)).trans (hreach b (Or.inr hbα)).symm
      · exact (hreach a (Or.inr haα)).trans (hreach b (Or.inl hbx)).symm
  · push Not at ha
    refine ⟨fun ⟨k, hk⟩ ↦ Or.inl ⟨k, (hout a ha.1 ha.2 k).symm.trans hk⟩, ?_⟩
    rintro (⟨k, hk⟩ | ⟨hax, _⟩ | ⟨haα, _⟩)
    · exact ⟨k, (hout a ha.1 ha.2 k).trans hk⟩
    · exact (ha.1 hax).elim
    · exact (ha.2 haα).elim

private lemma deleteFinset_spec {X : Type*} [Finite X]
    (S : Finset X) (ρ α : Perm X) (hα : Function.Involutive α) :
    ∃ α' : Perm X, Function.Involutive α' ∧
      (∀ x : X, (x ∈ S ∨ α x ∈ S) → α' x = x) ∧
      (∀ x : X, x ∉ S → α x ∉ S → α' x = α x) ∧
      permGenus ρ α' ≤ permGenus ρ α := by
  classical
  induction S using Finset.induction_on generalizing α with
  | empty => exact ⟨α, hα, fun _ h ↦ by simp at h, fun _ _ _ ↦ rfl, le_rfl⟩
  | @insert a s ha ih =>
    obtain ⟨α₁, hα₁, hfix₁, hkeep₁, hgen₁⟩ := ih α hα
    have hdel_fix : ∀ x : X, α₁ x = x → deleteInvolution α₁ a x = x := fun x hx ↦ by
      by_cases h1 : x = a
      · rw [h1]; exact deleteInvolution_apply_self α₁ a
      · by_cases h2 : x = α₁ a
        · rw [h2]; exact deleteInvolution_apply_partner hα₁ a
        · rw [deleteInvolution_apply_of_ne hα₁ h1 h2, hx]
    refine ⟨deleteInvolution α₁ a, involutive_deleteInvolution hα₁ a, ?_, ?_,
      (permGenus_deleteInvolution_le hα₁ a).trans hgen₁⟩
    · rintro x (hxs | hαxs)
      · rcases Finset.mem_insert.mp hxs with rfl | hmem
        · exact deleteInvolution_apply_self α₁ x
        · exact hdel_fix x (hfix₁ x (Or.inl hmem))
      · rcases Finset.mem_insert.mp hαxs with hαxa | hmem
        · have hxa : x = α a := by rw [← hαxa, hα x]
          by_cases hαas : α a ∈ s
          · exact hdel_fix x (hfix₁ x (Or.inl (hxa ▸ hαas)))
          · rw [hxa, ← hkeep₁ a ha hαas]; exact deleteInvolution_apply_partner hα₁ a
        · exact hdel_fix x (hfix₁ x (Or.inr hmem))
    · intro x hx hαx
      have h1 : α₁ x = α x := hkeep₁ x (fun h ↦ hx (Finset.mem_insert_of_mem h))
        (fun h ↦ hαx (Finset.mem_insert_of_mem h))
      rw [deleteInvolution_apply_of_ne hα₁ (fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h)))
        (fun h ↦ hαx (Finset.mem_insert.mpr (Or.inl (h1.symm.trans (by rw [h, hα₁ a]))))), h1]

private lemma graphGenus_le_of_copy {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    H.graphGenus ≤ G.graphGenus := by
  classical
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  let P : G.Dart → Prop := fun d ↦ ∃ u v, H.Adj u v ∧ f u = d.fst ∧ f v = d.snd
  let S : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ ¬ P d)
  obtain ⟨α', hα', hfix, hkeep, hpg⟩ := deleteFinset_spec S ρ (dartSymmPerm G)
    (involutive_dartSymmPerm G)
  have hP_symm : ∀ d : G.Dart, P d → P d.symm :=
    fun _ ⟨u, v, huv, h1, h2⟩ ↦ ⟨v, u, huv.symm, h2, h1⟩
  have hact : ∀ d : G.Dart, α' d ≠ d ↔ P d := fun d ↦ by
    by_cases hp : P d
    · rw [hkeep d (by simp [S, hp]) (by simp [S, hP_symm d hp])]
      exact ⟨fun _ ↦ hp, fun _ ↦ dartSymmPerm_ne G d⟩
    · rw [hfix d (Or.inl (by simp [S, hp]))]
      exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hp h).elim⟩
  obtain ⟨ρA, hscA, hgenA⟩ := exists_restrict_active_of_involutive_aux
    (Fintype.card {d : G.Dart // α' d = d}) (ρ := ρ) hα' rfl
  let e : {d : G.Dart // α' d ≠ d} ≃ H.Dart :=
    { toFun := fun d ↦ let h := (hact d.val).mp d.property
        ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1⟩
      invFun := fun d ↦ ⟨⟨(f d.fst, f d.snd), f.toHom.map_adj d.adj⟩,
        (hact _).mpr ⟨d.fst, d.snd, d.adj, rfl, rfl⟩⟩
      left_inv := fun d ↦ Subtype.ext (Dart.ext _ _ (by
        have h := (hact d.val).mp d.property
        exact Prod.ext h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2))
      right_inv := fun d ↦ Dart.ext _ _ (by
        have h : P ⟨(f d.fst, f d.snd), f.toHom.map_adj d.adj⟩ := ⟨d.fst, d.snd, d.adj, rfl, rfl⟩
        exact Prod.ext (f.injective h.choose_spec.choose_spec.2.1)
          (f.injective h.choose_spec.choose_spec.2.2)) }
  have hrot : IsGraphRotation H (e.permCongr ρA) := fun d₁ d₂ ↦ by
    rw [sameCycle_permCongr_iff, hscA, hρ]; exact f.injective.eq_iff
  have hsymm : e.permCongr (α'.subtypePerm (fun y ↦ by rw [hα' y]; exact ne_comm)) =
      dartSymmPerm H := Equiv.ext fun d ↦ e.symm.injective (Subtype.ext (Dart.ext _ _ (by
    have hP0 : P ⟨(f d.fst, f d.snd), f.toHom.map_adj d.adj⟩ := ⟨d.fst, d.snd, d.adj, rfl, rfl⟩
    have hP1 : P ⟨(f d.snd, f d.fst), f.toHom.map_adj d.adj.symm⟩ :=
      ⟨d.snd, d.fst, d.adj.symm, rfl, rfl⟩
    have hk : α' ⟨(f d.fst, f d.snd), f.toHom.map_adj d.adj⟩ =
        ⟨(f d.snd, f d.fst), f.toHom.map_adj d.adj.symm⟩ := by
      rw [hkeep _ (by simp [S, hP0]) (by simp [S, hP1])]; rfl
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change (α' ⟨(f d.fst, f d.snd), f.toHom.map_adj d.adj⟩).toProd = (f d.snd, f d.fst)
    rw [hk])))
  exact (graphGenus_le_rotationGenus hrot).trans (by
    rw [rotationGenus_eq_permGenus, ← hsymm, permGenus_permCongr]
    exact hgenA.trans (hpg.trans (by rw [← rotationGenus_eq_permGenus, hgen])))

private lemma graphGenus_contractEdge_of_disjoint_nbhd {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (hdisj : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) :
    (G.contractEdge s(u, v)).graphGenus ≤ G.graphGenus := by
  classical
  let Gc := G.contractEdge s(u, v); let π := contractProj s(u, v)
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite Gc.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  let d₀ : G.Dart := ⟨(u, v), huv⟩
  have hnot_sc : ¬ ρ.SameCycle d₀ (dartSymmPerm G d₀) := by rw [hρ]; exact huv.ne
  let ρ₁ := contractRot ρ (dartSymmPerm G) d₀; let α₁ := deleteInvolution (dartSymmPerm G) d₀
  have hpg₁ := permGenus_contract_of_not_sameCycle_le (involutive_dartSymmPerm G) hnot_sc
  have hα₁ : Function.Involutive α₁ := involutive_deleteInvolution (involutive_dartSymmPerm G) d₀
  have hsc₁ : ∀ a b : G.Dart, ρ₁.SameCycle a b ↔ π a.fst = π b.fst := fun a b ↦ by
    rw [sameCycle_contractRot_of_not_sameCycle hnot_sc, hρ, hρ, hρ, hρ, hρ, contractProj_eq_iff,
      Sym2.eq_iff]; rfl
  have hact_iff : ∀ d : G.Dart, α₁ d ≠ d ↔ d ≠ d₀ ∧ d ≠ d₀.symm := fun d ↦ by
    by_cases h1 : d = d₀
    · simp [h1, α₁]
    · by_cases h2 : d = d₀.symm
      · rw [h2]; simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_not]
        exact deleteInvolution_apply_partner (involutive_dartSymmPerm G) d₀
      · rw [deleteInvolution_apply_of_ne (involutive_dartSymmPerm G) h1 h2]
        exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ Dart.symm_ne d⟩
  obtain ⟨ρA, hscA, hgenA⟩ := exists_restrict_active_of_involutive_aux
    (Fintype.card {d : G.Dart // α₁ d = d}) (ρ := ρ₁) hα₁ rfl
  let A := {d : G.Dart // α₁ d ≠ d}
  let toGc : A → Gc.Dart := fun d ↦
    ⟨(π d.val.fst, π d.val.snd), by
      obtain ⟨hd0, hd0s⟩ := (hact_iff d.val).mp d.property
      refine ⟨fun heq ↦ ?_, d.val.fst, d.val.snd, d.val.adj, rfl, rfl⟩
      rcases contractProj_eq_iff.mp heq with hsame | hpair
      · exact d.val.fst_ne_snd hsame
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hd0 (Dart.ext _ _ (Prod.ext h1 h2))
        · exact hd0s (Dart.ext _ _ (Prod.ext h1 h2))⟩
  have hbij : Function.Bijective toGc := ⟨?_, ?_⟩
  · let ψ : A ≃ Gc.Dart := Equiv.ofBijective toGc hbij
    have hrot : IsGraphRotation Gc (ψ.permCongr ρA) := fun d₁ d₂ ↦ by
      rw [sameCycle_permCongr_iff, hscA, hsc₁]
      have h1 : π (ψ.symm d₁).val.fst = d₁.fst :=
        congrArg (fun d : Gc.Dart ↦ d.fst) (ψ.apply_symm_apply d₁)
      have h2 : π (ψ.symm d₂).val.fst = d₂.fst :=
        congrArg (fun d : Gc.Dart ↦ d.fst) (ψ.apply_symm_apply d₂)
      rw [h1, h2]
    have hsymm : ψ.permCongr (α₁.subtypePerm (fun y ↦ by rw [hα₁ y]; exact ne_comm)) =
        dartSymmPerm Gc := Equiv.ext fun d ↦ Dart.ext _ _ (by
      obtain ⟨h1, h2⟩ := (hact_iff (ψ.symm d).val).mp (ψ.symm d).property
      change (π (α₁ (ψ.symm d).val).fst, π (α₁ (ψ.symm d).val).snd) = (d.snd, d.fst)
      rw [deleteInvolution_apply_of_ne (involutive_dartSymmPerm G) h1 h2]
      exact Prod.ext (congrArg (fun z : Gc.Dart ↦ z.snd) (ψ.apply_symm_apply d))
        (congrArg (fun z : Gc.Dart ↦ z.fst) (ψ.apply_symm_apply d)))
    exact (graphGenus_le_rotationGenus hrot).trans (by
      rw [rotationGenus_eq_permGenus, ← hsymm, permGenus_permCongr]
      exact hgenA.trans (hpg₁.trans (by rw [← rotationGenus_eq_permGenus, hgen])))
  · intro a b hab
    have hfst : π a.val.fst = π b.val.fst := congrArg (fun d : Gc.Dart ↦ d.fst) hab
    have hsnd : π a.val.snd = π b.val.snd := congrArg (fun d : Gc.Dart ↦ d.snd) hab
    have h_eq1 : a.val.fst = b.val.fst := by
      rcases contractProj_eq_iff.mp hfst with h | h
      · exact h
      · have hsnd_eq : a.val.snd = b.val.snd := by
          rcases contractProj_eq_iff.mp hsnd with h' | h'
          · exact h'
          · exfalso; apply (toGc a).fst_ne_snd
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              rcases Sym2.eq_iff.mp h' with ⟨h2, _⟩ | ⟨h2, _⟩
            · exact (a.val.fst_ne_snd (h1.trans h2.symm)).elim
            · exact contractProj_eq_iff.mpr (Or.inr (by rw [h1, h2]))
            · exact contractProj_eq_iff.mpr (Or.inr (by rw [h1, h2, Sym2.eq_swap]))
            · exact (a.val.fst_ne_snd (h1.trans h2.symm)).elim
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hdisj a.val.snd ⟨h1 ▸ a.val.adj, hsnd_eq ▸ (h2 ▸ b.val.adj)⟩).elim
        · exact (hdisj a.val.snd ⟨hsnd_eq ▸ (h2 ▸ b.val.adj), h1 ▸ a.val.adj⟩).elim
    have h_eq2 : a.val.snd = b.val.snd := by
      rcases contractProj_eq_iff.mp hsnd with h | h
      · exact h
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hdisj a.val.fst ⟨(h1 ▸ a.val.adj).symm, (h_eq1 ▸ (h2 ▸ b.val.adj)).symm⟩).elim
        · exact (hdisj a.val.fst ⟨(h_eq1 ▸ (h2 ▸ b.val.adj)).symm, (h1 ▸ a.val.adj).symm⟩).elim
    exact Subtype.ext (Dart.ext _ _ (Prod.ext h_eq1 h_eq2))
  · intro d
    obtain ⟨hne_c, x, y, hxy, hx, hy⟩ := d.adj
    have hp : s(x, y) ≠ s(u, v) := fun h ↦
      hne_c (hx.symm.trans ((contractProj_eq_iff.mpr (Or.inr h)).trans hy))
    refine ⟨⟨⟨(x, y), hxy⟩, (hact_iff _).mpr ⟨fun h ↦ hp (by
      have h1 : x = u := congrArg (fun z : G.Dart ↦ z.fst) h
      have h2 : y = v := congrArg (fun z : G.Dart ↦ z.snd) h
      rw [h1, h2]), fun h ↦ hp (by
      have h1 : x = v := congrArg (fun z : G.Dart ↦ z.fst) h
      have h2 : y = u := congrArg (fun z : G.Dart ↦ z.snd) h
      rw [h1, h2, Sym2.eq_swap])⟩⟩, Dart.ext _ _ (Prod.ext hx hy)⟩

private lemma graphGenus_contractEdge_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.contractEdge e).graphGenus ≤ G.graphGenus := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∧ ¬ (a = v ∧ G.Adj u b) ∧ ¬ (b = v ∧ G.Adj u a)
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun a ⟨h1, _, _⟩ ↦ G.loopless.irrefl a h1⟩ }
  have hle : G' ≤ G := fun _ _ h ↦ h.1
  have huv' : G'.Adj u v := ⟨huv, fun h ↦ huv.ne h.1, fun h ↦ G.loopless.irrefl u h.2⟩
  have hdisj : ∀ w : V, ¬ (G'.Adj u w ∧ G'.Adj v w) := fun w ⟨huw, hvw⟩ ↦ hvw.2.1 ⟨rfl, huw.1⟩
  have heq : G'.contractEdge s(u, v) = G.contractEdge s(u, v) := by
    ext x y
    refine ⟨fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ⟨hne, a, b, hab.1, ha, hb⟩,
      fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ?_⟩
    by_cases h1 : a = v ∧ G.Adj u b
    · have hbv : b ≠ v := h1.1 ▸ hab.ne.symm
      exact ⟨hne, u, b, ⟨h1.2, fun h ↦ huv.ne h.1, fun h ↦ hbv h.1⟩,
        (contractProj_eq_iff.mpr (Or.inr rfl)).trans (h1.1 ▸ ha), hb⟩
    · by_cases h2 : b = v ∧ G.Adj u a
      · have hav : a ≠ v := h2.1 ▸ hab.ne
        exact ⟨hne, a, u, ⟨h2.2.symm, fun h ↦ hav h.1, fun h ↦ huv.ne h.1⟩,
          ha, (contractProj_eq_iff.mpr (Or.inr rfl)).trans (h2.1 ▸ hb)⟩
      · exact ⟨hne, a, b, ⟨hab, h1, h2⟩, ha, hb⟩
  rw [← heq]
  exact (graphGenus_contractEdge_of_disjoint_nbhd G' huv' hdisj).trans
    (graphGenus_le_of_copy ⟨Hom.ofLE hle, Function.injective_id⟩)

private lemma isStepMinor_finite_left {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStepMinor H G) : Finite V → Finite W := by
  induction h with
  | of_copy f => intro _; exact Finite.of_injective f f.injective
  | contract _ => intro _; exact Quotient.finite _
  | refl _ => exact id
  | trans _ _ ih₁ ih₂ => intro hV; exact ih₁ (ih₂ hV)

private lemma graphGenus_le_of_isStepMinor {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStepMinor H G) : ∀ [Finite W] [Finite V], H.graphGenus ≤ G.graphGenus := by
  induction h with
  | refl => intro _ _; exact le_rfl
  | trans _ h₂ ih₁ ih₂ =>
    intro _ hV
    have _ : Finite _ := isStepMinor_finite_left h₂ hV
    exact ih₁.trans ih₂
  | of_copy f => intro _ _; exact graphGenus_le_of_copy f
  | contract he => intro _ _; exact graphGenus_contractEdge_le _ he

/-- Orientable combinatorial genus is monotone under graph minors: if `IsMinor H G`, then
`H.graphGenus ≤ G.graphGenus`. -/
theorem IsMinor.graphGenus_le {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) :
    H.graphGenus ≤ G.graphGenus := by
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let H₀ : SimpleGraph (Fin (Nat.card W)) := H.comap eW.symm
  let G₀ : SimpleGraph (Fin (Nat.card V)) := G.comap eV.symm
  let isoH : H ≃g H₀ := { toEquiv := eW, map_rel_iff' := by simp [H₀] }
  let isoG : G ≃g G₀ := { toEquiv := eV, map_rel_iff' := by simp [G₀] }
  have hstep : IsStepMinor H₀ G₀ :=
    isMinor_iff_isStepMinor.mp (isoH.isMinor_congr_left.mp (isoG.isMinor_congr_right.mp h))
  rw [isoH.graphGenus_eq, isoG.graphGenus_eq]
  exact graphGenus_le_of_isStepMinor hstep

end MinorMonotonicity

end SimpleGraph
