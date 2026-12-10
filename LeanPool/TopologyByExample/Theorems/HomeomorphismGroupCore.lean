/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.CompactOpen
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Core ZFC obstruction theorems for homeomorphism group properties

This file proves the core ZFC implication and obstruction theorems linking the eleven new
homeomorphism-group properties of `HomeomorphismGroupProperties` with homogeneity, rigidity,
groupability, separation (`T₀`, `T₁`, `T₂`), compactness, connectedness, metrizability,
discreteness, and finiteness.

Highlights include:
* Subsingleton and empty-vs-singleton characterisations (`rigid_not_hfpp_subsingleton`,
  `subsingleton_admitsGroup_hfpp`, `subsingleton_hfpp_admitsGroup`).
* Size and algebraic hierarchies (`finite_finiteHomeomorphismGroup`,
  `finiteHomeomorphismGroup_torsionHomeomorphismGroup`,
  `homogeneous_abelian_uniquelyHomogeneous`, `bihomogeneous_abelian_torsion`).
* Orbit and local homogeneity obstructions (Ford's theorem `openOrbits_connected_homogeneous`,
  `openOrbits_compact_finitelyManyOrbits`, `openOrbits_rigid_subsingleton`,
  `finitelyManyOrbits_rigid_finite`).
* $T_0$ and finiteness collapses (`finite_t0_homogeneous_discrete`,
  `compact_t2_homogeneous_countableHomeo_finite`, `discrete_countableHomeo_finite`,
  `discrete_torsionHomeo_finite`, `discrete_abelianHomeo_finite`,
  `discrete_uniquelyHomogeneous_finite`, `discrete_uniquelyHomogeneous_abelian`,
  `discrete_hfpp_subsingleton`).
* Strong 2-homogeneity and SLH obstructions
  (`stronglyTwoHomogeneous_not_connected_totallySeparated`,
  `stronglyTwoHomogeneous_abelian_t0_discrete`,
  `stronglyTwoHomogeneous_uniquelyHomogeneous_t0_discrete`,
  `slh_abelian_t0_discrete`, `slh_uniquelyHomogeneous_t0_discrete`).
* Arens's theorem (`compact_t2_compactOpenHomeoGroup`) and discrete/finite/$T_1$ criteria
  (`discrete_compactOpenHomeoGroup`, `finite_t0_compactOpenHomeoGroup`,
  `t1_finiteHomeo_compactOpenHomeoGroup`).
* Fixed-point obstructions (`fixedPointProperty_hfpp`, `uniquelyHomogeneous_hfpp_subsingleton`,
  `admitsGroup_hfpp_subsingleton`) and Pontryagin separation (`t0_admitsGroup_t2`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.HomeoGroups

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Private helpers -/

/-- On a discrete space, any equivalence `e : X ≃ X` is an autohomeomorphism. -/
def discreteHomeomorph [DiscreteTopology X] (e : X ≃ X) : X ≃ₜ X where
  toEquiv := e
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- In a space with at most one point, every autohomeomorphism is the identity. -/
theorem subsingleton_rigid [Subsingleton X] : RigidSpace X :=
  ⟨fun h ↦ by ext x; exact Subsingleton.elim _ _⟩

/-- In a finite `T₀` space, an autohomeomorphism satisfying `x ⤳ h x` for all `x` is the
identity. -/
private theorem eq_refl_of_forall_specializes_of_finite [Finite X] [T0Space X]
    (h : X ≃ₜ X) (hle : ∀ x : X, x ⤳ h x) : h = Homeomorph.refl X := by
  have hiter : ∀ (n : ℕ) (x : X), x ⤳ (h : X → X)^[n] x := by
    intro n
    induction n with
    | zero => intro x; exact specializes_rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans (hle _)
  -- Since `X ≃ₜ X` is finite, `h` has a positive iterate equal to `id`.
  have hfin : Finite (X ≃ₜ X) :=
    Finite.of_injective (fun f : X ≃ₜ X ↦ (f : X → X)) (fun _ _ hab ↦ Homeomorph.ext (congrFun hab))
  have ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧
      (fun n : ℕ ↦ (h : X → X)^[n]) i = (fun n : ℕ ↦ (h : X → X)^[n]) j := by
    have hnot : ¬Injective (fun n : ℕ ↦ (h : X → X)^[n]) := by
      have : Finite (X → X) := inferInstance
      exact not_injective_infinite_finite _
    unfold Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  have hper : (h : X → X)^[j - i] = id := by
    funext x
    have h1 : (h : X → X)^[i] ((h : X → X)^[j - i] x) = (h : X → X)^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
      exact (congrFun heq x).symm
    exact (h.injective.iterate i) h1
  ext x
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have h1 : h x ⤳ (h : X → X)^[j - i - 1] (h x) := hiter (j - i - 1) (h x)
  have h2 : (h : X → X)^[j - i - 1] (h x) = x := by
    have hk : j - i - 1 + 1 = j - i := Nat.sub_add_cancel hpos
    calc
      (h : X → X)^[j - i - 1] (h x) = (h : X → X)^[j - i - 1 + 1] x :=
        (Function.iterate_succ_apply (h : X → X) (j - i - 1) x).symm
      _ = (h : X → X)^[j - i] x := by rw [hk]
      _ = x := congrFun hper x
  rw [h2] at h1
  exact ((hle x).antisymm h1).eq.symm

/-- Every space with `≥ 3` points and a discrete topology has a non-abelian homeomorphism group. -/
private theorem not_abelian_of_three_discrete [DiscreteTopology X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬AbelianHomeomorphismGroup X := by
  intro habgrp
  classical
  let f : X ≃ₜ X := discreteHomeomorph (Equiv.swap a b)
  let g : X ≃ₜ X := discreteHomeomorph (Equiv.swap a c)
  have hcomm := congrArg (fun k : X ≃ₜ X ↦ k a) (AbelianHomeomorphismGroup.out f g)
  have h1 : (f.trans g) a = b := by
    change Equiv.swap a c (Equiv.swap a b a) = b
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
  have h2 : (g.trans f) a = c := by
    change Equiv.swap a b (Equiv.swap a c a) = c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  rw [h1, h2] at hcomm
  exact hbc hcomm

omit [TopologicalSpace X] in
/-- Every finite set of size `≤ 2` is finite (helper for card-2 collapses). -/
private theorem finite_of_le_two (h : ∀ a b c : X, a = b ∨ a = c ∨ b = c) : Finite X := by
  by_cases hne : Nonempty X
  · obtain ⟨a⟩ := hne
    by_cases hsub : ∀ x : X, x = a
    · have : Subsingleton X := ⟨fun x y ↦ (hsub x).trans (hsub y).symm⟩
      infer_instance
    · push Not at hsub
      obtain ⟨b, hba⟩ := hsub
      refine Finite.of_surjective (fun t : Bool ↦ if t then a else b) (fun x ↦ ?_)
      rcases h a b x with hab | hax | hbx
      · exact absurd hab.symm hba
      · exact ⟨true, by simp [hax]⟩
      · exact ⟨false, by simp [hbx]⟩
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- Every space with at most two points has an abelian homeomorphism group. -/
private theorem abelian_of_le_two (h : ∀ a b c : X, a = b ∨ a = c ∨ b = c) :
    AbelianHomeomorphismGroup X := by
  refine ⟨fun f g ↦ ?_⟩
  have h_id_of_fix : ∀ (k : X ≃ₜ X) (x : X), k x = x → ∀ y, k y = y := fun k x hkx y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact hkx
    · rcases h x y (k y) with h1 | h2 | h3
      · exact absurd h1 hxy
      · exact absurd (k.injective (h2.symm.trans hkx.symm)) (Ne.symm hxy)
      · exact h3.symm
  ext x
  by_cases hfx : f x = x
  · have hf_id : ∀ y, f y = y := h_id_of_fix f x hfx
    change g (f x) = f (g x)
    rw [hf_id, hf_id]
  · by_cases hgx : g x = x
    · have hg_id : ∀ y, g y = y := h_id_of_fix g x hgx
      change g (f x) = f (g x)
      rw [hg_id, hg_id]
    · have hfg : f x = g x := by
        rcases h x (f x) (g x) with h1 | h2 | h3
        · exact absurd h1.symm hfx
        · exact absurd h2.symm hgx
        · exact h3
      have hff : f (f x) = x := by
        rcases h x (f x) (f (f x)) with h1 | h2 | h3
        · exact absurd h1.symm hfx
        · exact h2.symm
        · exact absurd (f.injective h3) (Ne.symm hfx)
      have hgg : g (g x) = x := by
        rcases h x (g x) (g (g x)) with h1 | h2 | h3
        · exact absurd h1.symm hgx
        · exact h2.symm
        · exact absurd (g.injective h3) (Ne.symm hgx)
      change g (f x) = f (g x)
      rw [hfg, hgg, ← hfg, hff]

/-! ### Subsingleton and empty-vs-singleton characterisations -/

/-- Every space with at most one point has a finite homeomorphism group. -/
theorem subsingleton_finiteHomeomorphismGroup [Subsingleton X] : FiniteHomeomorphismGroup X := by
  have : Subsingleton (X ≃ₜ X) := ⟨fun f g ↦ by ext x; exact Subsingleton.elim _ _⟩
  exact ⟨inferInstance⟩

/-- Every space with at most one point has a countable homeomorphism group. -/
theorem subsingleton_countableHomeomorphismGroup [Subsingleton X] :
    CountableHomeomorphismGroup X := by
  have : Subsingleton (X ≃ₜ X) := ⟨fun f g ↦ by ext x; exact Subsingleton.elim _ _⟩
  exact ⟨inferInstance⟩

/-- Every space with at most one point has an abelian homeomorphism group. -/
theorem subsingleton_abelianHomeomorphismGroup [Subsingleton X] : AbelianHomeomorphismGroup X :=
  ⟨fun f g ↦ by ext x; exact Subsingleton.elim _ _⟩

/-- Every space with at most one point has a torsion homeomorphism group. -/
theorem subsingleton_torsionHomeomorphismGroup [Subsingleton X] : TorsionHomeomorphismGroup X :=
  ⟨fun _ ↦ ⟨1, Nat.one_pos, funext fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Every space with at most one point has a compact-open topological homeomorphism group. -/
theorem subsingleton_compactOpenHomeoGroup [Subsingleton X] : CompactOpenHomeoGroup X := by
  have : Subsingleton (X ≃ₜ X) := ⟨fun f g ↦ by ext x; exact Subsingleton.elim _ _⟩
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have : DiscreteTopology (X ≃ₜ X) := inferInstance
  exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- Every space with at most one point is strongly 2-homogeneous. -/
theorem subsingleton_stronglyTwoHomogeneousSpace [Subsingleton X] :
    StronglyTwoHomogeneousSpace X :=
  ⟨fun x₁ x₂ _ _ hne _ ↦ absurd (Subsingleton.elim x₁ x₂) hne⟩

/-- Every space with at most one point is uniquely homogeneous. -/
theorem subsingleton_uniquelyHomogeneousSpace [Subsingleton X] : UniquelyHomogeneousSpace X :=
  ⟨fun _ _ ↦ ⟨Homeomorph.refl X, Subsingleton.elim _ _,
    fun _ _ ↦ by ext z; exact Subsingleton.elim _ _⟩⟩

/-- Every space with at most one point has finitely many homeomorphism orbits. -/
theorem subsingleton_finitelyManyOrbitsSpace [Subsingleton X] : FinitelyManyOrbitsSpace X :=
  ⟨inferInstance⟩

/-- Every space with at most one point has open homeomorphism orbits. -/
theorem subsingleton_openOrbitsSpace [Subsingleton X] : OpenOrbitsSpace X :=
  ⟨fun _ ↦ isOpen_discrete _⟩

/-- Every space with at most one point is strongly locally homogeneous. -/
theorem subsingleton_stronglyLocallyHomogeneousSpace [Subsingleton X] :
    StronglyLocallyHomogeneousSpace X :=
  ⟨fun x W _ hxW ↦ ⟨{x}, isOpen_discrete _, rfl, singleton_subset_iff.2 hxW,
    fun a ha b hb ↦ ⟨Homeomorph.refl X, by rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]; rfl,
      fun _ _ ↦ rfl⟩⟩⟩

/-- Every space with the homeomorphism fixed-point property is nonempty. -/
theorem hfpp_nonempty [HomeomorphismFixedPointProperty X] : Nonempty X := by
  obtain ⟨x, _⟩ := HomeomorphismFixedPointProperty.out (Homeomorph.refl X)
  exact ⟨x⟩

/-- A nonempty rigid space has the homeomorphism fixed-point property. -/
theorem rigid_nonempty_hfpp [RigidSpace X] [Nonempty X] : HomeomorphismFixedPointProperty X := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨x, by rw [RigidSpace.out h]; rfl⟩

/-- A rigid space failing the homeomorphism fixed-point property is empty, hence subsingleton. -/
theorem rigid_not_hfpp_subsingleton [RigidSpace X]
    (h : ¬HomeomorphismFixedPointProperty X) : Subsingleton X := by
  have hempty : IsEmpty X := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact h rigid_nonempty_hfpp
  infer_instance

/-- A rigid space failing the homeomorphism fixed-point property is empty, hence cannot admit a
topological group structure. -/
theorem rigid_not_hfpp_not_admitsGroup [RigidSpace X]
    (h : ¬HomeomorphismFixedPointProperty X) : ¬AdmitsTopologicalGroupStructure X := by
  rintro ⟨⟨_, _⟩⟩
  have : Nonempty X := ⟨1⟩
  exact h rigid_nonempty_hfpp

/-- A subsingleton space admitting a topological group structure has one point, hence has the
homeomorphism fixed-point property. -/
theorem subsingleton_admitsGroup_hfpp [Subsingleton X] [AdmitsTopologicalGroupStructure X] :
    HomeomorphismFixedPointProperty X := by
  obtain ⟨_, _⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  have : Nonempty X := ⟨1⟩
  have : RigidSpace X := subsingleton_rigid
  exact rigid_nonempty_hfpp

/-- A subsingleton space with the homeomorphism fixed-point property has one point, hence admits a
topological group structure. -/
theorem subsingleton_hfpp_admitsGroup [Subsingleton X] [HomeomorphismFixedPointProperty X] :
    AdmitsTopologicalGroupStructure X := by
  have : Nonempty X := hfpp_nonempty
  exact PolishSpaces.nonempty_subsingleton_admitsTopologicalGroupStructure

/-! ### Basic algebraic, cardinality, and fixed-point implications -/

/-- Every rigid space has a finite homeomorphism group. -/
theorem rigid_finiteHomeomorphismGroup [RigidSpace X] : FiniteHomeomorphismGroup X := by
  have : Subsingleton (X ≃ₜ X) := ⟨fun f g ↦ (RigidSpace.out f).trans (RigidSpace.out g).symm⟩
  exact ⟨inferInstance⟩

/-- Every finite space has a finite homeomorphism group. -/
theorem finite_finiteHomeomorphismGroup [Finite X] : FiniteHomeomorphismGroup X :=
  ⟨Finite.of_injective (fun f : X ≃ₜ X ↦ (f : X → X))
    (fun _ _ h ↦ Homeomorph.ext (congrFun h))⟩

/-- Every space with a finite homeomorphism group has a countable homeomorphism group. -/
theorem finiteHomeomorphismGroup_countableHomeomorphismGroup [FiniteHomeomorphismGroup X] :
    CountableHomeomorphismGroup X := by
  have := FiniteHomeomorphismGroup.out (X := X)
  exact ⟨inferInstance⟩

/-- Every space with a finite homeomorphism group has a torsion homeomorphism group. -/
theorem finiteHomeomorphismGroup_torsionHomeomorphismGroup [FiniteHomeomorphismGroup X] :
    TorsionHomeomorphismGroup X := by
  have := FiniteHomeomorphismGroup.out (X := X)
  refine ⟨fun f ↦ ?_⟩
  let pow : ℕ → (X ≃ₜ X) := Nat.rec (Homeomorph.refl X) (fun _ acc ↦ acc.trans f)
  have hpow_coe : ∀ n : ℕ, (pow n : X → X) = (f : X → X)^[n] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      change f (pow n x) = (f : X → X)^[n + 1] x
      rw [ih, Function.iterate_succ_apply']
  have hnot : ¬Injective pow := not_injective_infinite_finite pow
  unfold Injective at hnot
  push Not at hnot
  obtain ⟨i, j, heq, hne⟩ := hnot
  have hlt_ex : ∃ a b : ℕ, a < b ∧ pow a = pow b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨a, b, hab, hpoweq⟩ := hlt_ex
  refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
  funext x
  have h1 : (f : X → X)^[a] ((f : X → X)^[b - a] x) = (f : X → X)^[a] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le, ← hpow_coe b, ← hpow_coe a,
      hpoweq]
  exact (f.injective.iterate a) h1

/-- Every rigid space has an abelian homeomorphism group. -/
theorem rigid_abelianHomeomorphismGroup [RigidSpace X] : AbelianHomeomorphismGroup X :=
  ⟨fun f g ↦ by rw [RigidSpace.out f, RigidSpace.out g]⟩

/-- Every rigid space has a compact-open topological homeomorphism group. -/
theorem rigid_compactOpenHomeoGroup [RigidSpace X] : CompactOpenHomeoGroup X := by
  have : Subsingleton (X ≃ₜ X) := ⟨fun f g ↦ (RigidSpace.out f).trans (RigidSpace.out g).symm⟩
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have : DiscreteTopology (X ≃ₜ X) := inferInstance
  exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- The fixed-point property implies the homeomorphism fixed-point property. -/
theorem fixedPointProperty_hfpp [FixedPointProperty X] : HomeomorphismFixedPointProperty X :=
  ⟨fun h ↦ FixedPointProperty.out h h.continuous⟩

/-- Every `T₀` space admitting a topological group structure is Hausdorff. -/
theorem t0_admitsGroup_t2 [T0Space X] [AdmitsTopologicalGroupStructure X] : T2Space X := by
  obtain ⟨_, _⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  infer_instance

/-! ### Transitivity, orbit, and local homogeneity implications -/

/-- Every strongly 2-homogeneous space is bihomogeneous. -/
theorem stronglyTwoHomogeneous_bihomogeneous [StronglyTwoHomogeneousSpace X] :
    BihomogeneousSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨Homeomorph.refl X, rfl, rfl⟩
  · exact StronglyTwoHomogeneousSpace.out x y y x hxy hxy.symm

/-- Every uniquely homogeneous space is homogeneous. -/
theorem uniquelyHomogeneous_homogeneous [UniquelyHomogeneousSpace X] : HomogeneousSpace X :=
  ⟨fun x y ↦ let ⟨h, hh, _⟩ := UniquelyHomogeneousSpace.out x y; ⟨h, hh⟩⟩

/-- Every homogeneous space has finitely many homeomorphism orbits. -/
theorem homogeneous_finitelyManyOrbits [HomogeneousSpace X] : FinitelyManyOrbitsSpace X := by
  have : Subsingleton (Quotient (homeoOrbitSetoid X)) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y => exact Quotient.sound (HomogeneousSpace.out x y)
  exact ⟨inferInstance⟩

/-- Every finite space has finitely many homeomorphism orbits. -/
theorem finite_finitelyManyOrbits [Finite X] : FinitelyManyOrbitsSpace X :=
  ⟨Finite.of_surjective (Quotient.mk (homeoOrbitSetoid X)) Quotient.mk_surjective⟩

/-- Every homogeneous space has open homeomorphism orbits. -/
theorem homogeneous_openOrbits [HomogeneousSpace X] : OpenOrbitsSpace X := by
  refine ⟨fun x ↦ ?_⟩
  have : {y : X | ∃ h : X ≃ₜ X, h x = y} = univ :=
    eq_univ_iff_forall.2 fun y ↦ HomogeneousSpace.out x y
  rw [this]
  exact isOpen_univ

/-- Every strongly locally homogeneous space has open homeomorphism orbits. -/
theorem slh_openOrbits [StronglyLocallyHomogeneousSpace X] : OpenOrbitsSpace X := by
  refine ⟨fun x ↦ isOpen_iff_mem_nhds.2 fun y ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨U, hUo, hyU, _, hU⟩ := StronglyLocallyHomogeneousSpace.out y univ isOpen_univ trivial
  refine mem_nhds_iff.2 ⟨U, fun z hzU ↦ ?_, hUo, hyU⟩
  obtain ⟨k, hkyz, _⟩ := hU y hyU z hzU
  exact ⟨h.trans k, by simp [hh, hkyz]⟩

/-- Every discrete space is strongly 2-homogeneous. -/
theorem discrete_stronglyTwoHomogeneous [DiscreteTopology X] : StronglyTwoHomogeneousSpace X := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  classical
  let s₁ : Equiv.Perm X := Equiv.swap x₁ y₁
  let s₂ : Equiv.Perm X := Equiv.swap (s₁ x₂) y₂
  let e : X ≃ X := s₁.trans s₂
  have hs₁x₁ : s₁ x₁ = y₁ := Equiv.swap_apply_left x₁ y₁
  have hs₁x₂_ne : s₁ x₂ ≠ y₁ := by
    intro heq
    exact hx (s₁.injective (hs₁x₁.trans heq.symm))
  have he1 : e x₁ = y₁ := by
    change s₂ (s₁ x₁) = y₁
    rw [hs₁x₁]
    exact Equiv.swap_apply_of_ne_of_ne hs₁x₂_ne.symm hy
  have he2 : e x₂ = y₂ := by
    change s₂ (s₁ x₂) = y₂
    exact Equiv.swap_apply_left (s₁ x₂) y₂
  exact ⟨discreteHomeomorph e, he1, he2⟩

/-- Every discrete space is strongly locally homogeneous. -/
theorem discrete_slh [DiscreteTopology X] : StronglyLocallyHomogeneousSpace X :=
  ⟨fun x W _ hxW ↦ ⟨{x}, isOpen_discrete _, rfl, singleton_subset_iff.2 hxW,
    fun a ha b hb ↦ ⟨Homeomorph.refl X, by rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]; rfl,
      fun _ _ ↦ rfl⟩⟩⟩

/-- Every discrete space has a compact-open topological homeomorphism group. -/
theorem discrete_compactOpenHomeoGroup [DiscreteTopology X] : CompactOpenHomeoGroup X := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have hsub : ∀ x y : X, IsOpen {h : X ≃ₜ X | h x = y} := fun x y ↦ by
    have ho : IsOpen {f : C(X, X) | MapsTo f {x} {y}} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (isOpen_discrete _)
    have heq : {h : X ≃ₜ X | h x = y} =
        Homeomorph.asContinuousMap ⁻¹' {f : C(X, X) | MapsTo f {x} {y}} := by
      ext h
      simp [MapsTo]
    rw [heq]
    exact ho.preimage continuous_induced_dom
  have hcont_iff : ∀ {Y : Type u} [TopologicalSpace Y] (φ : Y → X ≃ₜ X),
      Continuous φ ↔ ∀ x y : X, IsOpen {p : Y | φ p x = y} := fun {Y} _ φ ↦ by
    constructor
    · intro hφ x y
      exact (hsub x y).preimage hφ
    · intro hopen
      rw [continuous_induced_rng]
      change Continuous (fun p : Y ↦ (φ p).asContinuousMap)
      rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
      rintro _ ⟨K, hK, U, _, rfl⟩
      have hKfin : K.Finite := hK.finite_of_discrete
      have heq : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f : C(X, X) | MapsTo f K U} =
          ⋂ x ∈ K, ⋃ y ∈ U, {p : Y | φ p x = y} := by
        ext p
        simp [MapsTo]
      rw [heq]
      exact hKfin.isOpen_biInter fun x _ ↦ isOpen_biUnion fun y _ ↦ hopen x y
  refine ⟨?_, ?_⟩
  · rw [hcont_iff]
    intro x z
    have heq : {p : (X ≃ₜ X) × (X ≃ₜ X) | (p.1.trans p.2) x = z} =
        ⋃ y : X, ({f : X ≃ₜ X | f x = y} ×ˢ {g : X ≃ₜ X | g y = z}) := by
      ext ⟨f, g⟩
      simp
    rw [heq]
    exact isOpen_iUnion fun y ↦ (hsub x y).prod (hsub y z)
  · rw [hcont_iff]
    intro x y
    have heq : {h : X ≃ₜ X | h.symm x = y} = {h : X ≃ₜ X | h y = x} := by
      ext h
      change h.symm x = y ↔ h y = x
      rw [Homeomorph.symm_apply_eq, eq_comm]
    rw [heq]
    exact hsub y x

/-! ### Deep cross-axis obstructions -/

/-- Ford's theorem (orbit form): a connected space with open homeomorphism orbits is homogeneous. -/
theorem openOrbits_connected_homogeneous [OpenOrbitsSpace X] [PreconnectedSpace X] :
    HomogeneousSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  let O : Set X := {z : X | ∃ h : X ≃ₜ X, h x = z}
  have hOo : IsOpen O := OpenOrbitsSpace.out x
  have hOc : IsClosed O := by
    rw [← isOpen_compl_iff]
    have heq : Oᶜ = ⋃ z ∈ Oᶜ, {w : X | ∃ h : X ≃ₜ X, h z = w} := by
      ext w
      constructor
      · intro hw
        exact mem_biUnion hw ⟨Homeomorph.refl X, rfl⟩
      · intro hw
        obtain ⟨z, hz, h, rfl⟩ := mem_iUnion₂.1 hw
        rintro ⟨k, hk⟩
        exact hz ⟨k.trans h.symm, by simp [hk]⟩
    rw [heq]
    exact isOpen_biUnion fun z _ ↦ OpenOrbitsSpace.out z
  have hclopen : IsClopen O := ⟨hOc, hOo⟩
  have hOuniv : O = univ :=
    (isClopen_iff.1 hclopen).resolve_left (Nonempty.ne_empty ⟨x, Homeomorph.refl X, rfl⟩)
  have hy : y ∈ O := hOuniv ▸ mem_univ y
  exact hy

/-- A compact space with open homeomorphism orbits has finitely many homeomorphism orbits. -/
theorem openOrbits_compact_finitelyManyOrbits [OpenOrbitsSpace X] [CompactSpace X] :
    FinitelyManyOrbitsSpace X := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  have hcov : (univ : Set X) ⊆ ⋃ x : X, {y : X | ∃ h : X ≃ₜ X, h x = y} :=
    fun x _ ↦ mem_iUnion.2 ⟨x, Homeomorph.refl X, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ {y : X | ∃ h : X ≃ₜ X, h x = y}) (fun x ↦ OpenOrbitsSpace.out x) hcov
  refine ⟨(t : Set X), t.finite_toSet, fun y ↦ ?_⟩
  obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨x, hx, h⟩

/-- A rigid space with open homeomorphism orbits has at most one point. -/
theorem openOrbits_rigid_subsingleton [OpenOrbitsSpace X] [RigidSpace X] : Subsingleton X := by
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hO : {y : X | ∃ h : X ≃ₜ X, h x = y} = {x} := by
      ext y
      constructor
      · rintro ⟨h, rfl⟩
        rw [RigidSpace.out h]
        rfl
      · rintro rfl
        exact ⟨Homeomorph.refl X, rfl⟩
    rw [← hO]
    exact OpenOrbitsSpace.out x
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial] at hnot
  obtain ⟨a, b, hab⟩ := hnot
  classical
  have hrid := RigidSpace.out (discreteHomeomorph (Equiv.swap a b))
  have h1 : Equiv.swap a b a = a := congrArg (fun f : X ≃ₜ X ↦ f a) hrid
  rw [Equiv.swap_apply_left] at h1
  exact hab h1.symm

/-- A rigid space with finitely many homeomorphism orbits is finite. -/
theorem finitelyManyOrbits_rigid_finite [FinitelyManyOrbitsSpace X] [RigidSpace X] : Finite X := by
  have := FinitelyManyOrbitsSpace.out (X := X)
  refine Finite.of_injective (Quotient.mk (homeoOrbitSetoid X)) fun x y hxy ↦ ?_
  obtain ⟨h, hh⟩ := Quotient.exact hxy
  rw [RigidSpace.out h] at hh
  exact hh

/-- A homogeneous space with an abelian homeomorphism group is uniquely homogeneous. -/
theorem homogeneous_abelian_uniquelyHomogeneous [HomogeneousSpace X]
    [AbelianHomeomorphismGroup X] : UniquelyHomogeneousSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, hh⟩ := HomogeneousSpace.out x y
  refine ⟨h, hh, fun k hk ↦ ?_⟩
  ext z
  obtain ⟨g, hg⟩ := HomogeneousSpace.out x z
  have hcomm1 := congrArg (fun f : X ≃ₜ X ↦ f x) (AbelianHomeomorphismGroup.out g k)
  have hcomm2 := congrArg (fun f : X ≃ₜ X ↦ f x) (AbelianHomeomorphismGroup.out g h)
  change k (g x) = g (k x) at hcomm1
  change h (g x) = g (h x) at hcomm2
  rw [hg, hk] at hcomm1
  rw [hg, hh] at hcomm2
  exact hcomm1.trans hcomm2.symm

/-- Every bihomogeneous space with an abelian homeomorphism group has a torsion homeomorphism group
(in fact every autohomeomorphism has order dividing 2). -/
theorem bihomogeneous_abelian_torsion [BihomogeneousSpace X] [AbelianHomeomorphismGroup X] :
    TorsionHomeomorphismGroup X := by
  have : HomogeneousSpace X := PolishSpaces.bihomogeneous_homogeneous
  have : UniquelyHomogeneousSpace X := homogeneous_abelian_uniquelyHomogeneous
  refine ⟨fun f ↦ ⟨2, by omega, ?_⟩⟩
  funext x
  obtain ⟨g, hg1, hg2⟩ := BihomogeneousSpace.out x (f x)
  have hfg : f = g := by
    obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out x (f x)
    exact (huniq f rfl).trans (huniq g hg1).symm
  rw [hfg]
  change g (g x) = x
  rw [hg1, hg2]

/-- A homogeneous space with a finite homeomorphism group is finite. -/
theorem homogeneous_finiteHomeo_finite [HomogeneousSpace X] [FiniteHomeomorphismGroup X] :
    Finite X := by
  have := FiniteHomeomorphismGroup.out (X := X)
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact Finite.of_surjective (fun h : X ≃ₜ X ↦ h x₀) fun y ↦ HomogeneousSpace.out x₀ y
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- A homogeneous space with a countable homeomorphism group is countable. -/
theorem homogeneous_countableHomeo_countable [HomogeneousSpace X] [CountableHomeomorphismGroup X] :
    Countable X := by
  have := CountableHomeomorphismGroup.out (X := X)
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact Function.Surjective.countable (f := fun h : X ≃ₜ X ↦ h x₀)
      fun y ↦ HomogeneousSpace.out x₀ y
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance

/-- Every finite homogeneous `T₀` space is discrete. -/
theorem finite_t0_homogeneous_discrete [Finite X] [T0Space X] [HomogeneousSpace X] :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x₀
  -- Find a point whose closure is maximal or minimal; in a finite T₀ space, a closed singleton
  -- exists (take a point of minimal closure cardinality), hence by homogeneity every singleton is
  -- closed, so the finite space is T₁ and therefore discrete.
  classical
  have : Fintype X := Fintype.ofFinite X
  have hne : (Finset.univ : Finset X).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_min_image Finset.univ (fun x : X ↦ (closure ({x} : Set X)).toFinset.card) hne
  have hm_closed : IsClosed ({m} : Set X) := by
    suffices closure ({m} : Set X) = {m} by
      rw [← this]
      exact isClosed_closure
    ext y
    constructor
    · intro hy
      have hsub : closure ({y} : Set X) ⊆ closure ({m} : Set X) :=
        closure_minimal (singleton_subset_iff.2 hy) isClosed_closure
      have heq_fin : (closure ({y} : Set X)).toFinset = (closure ({m} : Set X)).toFinset :=
        Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.2 hsub)
          (hm y (Finset.mem_univ y))
      have heq : closure ({y} : Set X) = closure ({m} : Set X) := by
        ext z
        simpa using Finset.ext_iff.1 heq_fin z
      have hmy : m ∈ closure ({y} : Set X) := heq ▸ subset_closure (mem_singleton m)
      have hs1 : m ⤳ y := specializes_iff_mem_closure.2 hy
      have hs2 : y ⤳ m := specializes_iff_mem_closure.2 hmy
      exact mem_singleton_iff.2 (hs1.antisymm hs2).eq.symm
    · intro hy
      exact subset_closure hy
  have ht1 : T1Space X := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨h, hh⟩ := HomogeneousSpace.out m x
    have himg : h '' ({m} : Set X) = {x} := by simp [hh]
    rw [← himg]
    exact (h.isClosed_image (s := {m})).2 hm_closed
  exact isOpen_discrete _

/-- Every compact Hausdorff homogeneous space with a countable homeomorphism group is finite. -/
theorem compact_t2_homogeneous_countableHomeo_finite [CompactSpace X] [T2Space X]
    [HomogeneousSpace X] [CountableHomeomorphismGroup X] : Finite X := by
  have hcnt : Countable X := homogeneous_countableHomeo_countable
  by_cases hne : Nonempty X
  · have hbaire : BaireSpace X := inferInstance
    have hiso : HasIsolatedPoint X := by
      by_contra hno
      have hdense : ∀ x : X, Dense ({x}ᶜ : Set X) := fun x ↦ by
        rw [dense_iff_closure_eq, closure_compl, interior_singleton_eq_empty_of_not_isOpen]
        · simp
        · intro hopen
          exact hno ⟨x, hopen⟩
      have hopen : ∀ x : X, IsOpen ({x}ᶜ : Set X) := fun x ↦ isClosed_singleton.isOpen_compl
      have hdense_inter : Dense (⋂ x : X, ({x}ᶜ : Set X)) :=
        dense_iInter_of_isOpen hopen hdense
      have hempty : (⋂ x : X, ({x}ᶜ : Set X)) = ∅ := by
        ext x
        simp
      rw [hempty, dense_iff_closure_eq, closure_empty] at hdense_inter
      obtain ⟨x⟩ := hne
      exact absurd (hdense_inter.symm ▸ mem_univ x) (notMem_empty x)
    have hdisc : DiscreteTopology X := PolishSpaces.homogeneous_hasIsolatedPoint_discrete
    exact Set.finite_univ_iff.1 isCompact_univ.finite_of_discrete
  · have : IsEmpty X := not_nonempty_iff.1 hne
    infer_instance
where
  interior_singleton_eq_empty_of_not_isOpen {x : X} (hx : ¬IsOpen ({x} : Set X)) :
      interior ({x} : Set X) = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hyx : y = x := interior_subset hy
    subst hyx
    have : interior ({y} : Set X) = {y} :=
      Subset.antisymm interior_subset (singleton_subset_iff.2 hy)
    exact hx (this ▸ isOpen_interior)

omit [TopologicalSpace X] in
/-- Extend a permutation `σ` along an injection `e : α → X` by fixing points outside `range e`. -/
private noncomputable def extendPerm {α : Type*} (e : α → X) (he : Injective e)
    (σ : Equiv.Perm α) : Equiv.Perm X :=
  letI := Classical.decPred (· ∈ range e)
  { toFun := fun x ↦ if hx : x ∈ range e then e (σ hx.choose) else x
    invFun := fun x ↦ if hx : x ∈ range e then e (σ.symm hx.choose) else x
    left_inv := fun x ↦ by
      by_cases hx : x ∈ range e
      · have h1 : e (σ hx.choose) ∈ range e := ⟨σ hx.choose, rfl⟩
        simp only [hx, h1, ↓reduceDIte]
        have hch : h1.choose = σ hx.choose := he h1.choose_spec
        rw [hch, Equiv.symm_apply_apply, hx.choose_spec]
      · simp [hx]
    right_inv := fun x ↦ by
      by_cases hx : x ∈ range e
      · have h1 : e (σ.symm hx.choose) ∈ range e := ⟨σ.symm hx.choose, rfl⟩
        simp only [hx, h1, ↓reduceDIte]
        have hch : h1.choose = σ.symm hx.choose := he h1.choose_spec
        rw [hch, Equiv.apply_symm_apply, hx.choose_spec]
      · simp [hx] }

omit [TopologicalSpace X] in
private theorem extendPerm_apply {α : Type*} (e : α → X) (he : Injective e)
    (σ : Equiv.Perm α) (a : α) : extendPerm e he σ (e a) = e (σ a) := by
  classical
  have hmem : e a ∈ range e := ⟨a, rfl⟩
  change (if hx : e a ∈ range e then e (σ hx.choose) else e a) = e (σ a)
  simp only [hmem, ↓reduceDIte]
  have hch : hmem.choose = a := he hmem.choose_spec
  rw [hch]

/-- Every discrete space with a countable homeomorphism group is finite. -/
theorem discrete_countableHomeo_finite [DiscreteTopology X] [CountableHomeomorphismGroup X] :
    Finite X := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let ι := Infinite.natEmbedding X
  have hι : Injective ι := ι.injective
  let e : ℕ × Bool → X := fun p ↦ ι (2 * p.1 + if p.2 then 1 else 0)
  have he : Injective e := by
    intro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ h
    have h1 := hι h
    cases b₁ <;> cases b₂ <;> simp at h1 ⊢ <;> omega
  let swapPerm (f : ℕ → Bool) : Equiv.Perm (ℕ × Bool) :=
    { toFun := fun p ↦ if f p.1 then (p.1, !p.2) else p
      invFun := fun p ↦ if f p.1 then (p.1, !p.2) else p
      left_inv := fun ⟨n, b⟩ ↦ by cases hf : f n <;> cases b <;> simp [hf]
      right_inv := fun ⟨n, b⟩ ↦ by cases hf : f n <;> cases b <;> simp [hf] }
  let φ : (ℕ → Bool) → (X ≃ₜ X) := fun f ↦ discreteHomeomorph (extendPerm e he (swapPerm f))
  have hφ : Injective φ := by
    intro f g hfg
    funext n
    have hpt : φ f (e (n, false)) = φ g (e (n, false)) := congrArg (fun k : X ≃ₜ X ↦ k _) hfg
    have h1 : φ f (e (n, false)) = e (swapPerm f (n, false)) :=
      extendPerm_apply e he (swapPerm f) (n, false)
    have h2 : φ g (e (n, false)) = e (swapPerm g (n, false)) :=
      extendPerm_apply e he (swapPerm g) (n, false)
    rw [h1, h2] at hpt
    have h3 := he hpt
    cases hf : f n <;> cases hg : g n <;> simp [swapPerm, hf, hg] at h3 ⊢
  have := CountableHomeomorphismGroup.out (X := X)
  have hcnt : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases hb : g n n <;> simp [hb] at hnn

/-- Every discrete space with a torsion homeomorphism group is finite. -/
theorem discrete_torsionHomeo_finite [DiscreteTopology X] [TorsionHomeomorphismGroup X] :
    Finite X := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let ι := Infinite.natEmbedding X
  have hι : Injective ι := ι.injective
  let e : ℤ → X := fun k ↦ ι (Equiv.intEquivNat k)
  have he : Injective e := hι.comp Equiv.intEquivNat.injective
  let shiftPerm : Equiv.Perm ℤ := Equiv.addRight (1 : ℤ)
  let h : X ≃ₜ X := discreteHomeomorph (extendPerm e he shiftPerm)
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hstep : ∀ k : ℤ, h (e k) = e (k + 1) := fun k ↦
    extendPerm_apply e he shiftPerm k
  have hpow : ∀ m : ℕ, (h : X → X)^[m] (e 0) = e m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hstep]
      push_cast
      rfl
  have h0 : e (n : ℤ) = e 0 := (hpow n).symm.trans (congrFun hiter (e 0))
  have hne0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn.ne'
  exact hne0 (he h0)

/-- Every discrete space with an abelian homeomorphism group is finite (of size at most 2). -/
theorem discrete_abelianHomeo_finite [DiscreteTopology X] [AbelianHomeomorphismGroup X] :
    Finite X := by
  refine finite_of_le_two fun a b c ↦ ?_
  by_contra h
  push Not at h
  obtain ⟨hab, hac, hbc⟩ := h
  exact not_abelian_of_three_discrete hab hac hbc inferInstance

/-- Every uniquely homogeneous discrete space has at most 2 points, hence is finite. -/
theorem discrete_uniquelyHomogeneous_finite [DiscreteTopology X] [UniquelyHomogeneousSpace X] :
    Finite X := by
  refine finite_of_le_two fun a b c ↦ ?_
  by_contra h
  push Not at h
  obtain ⟨hab, hac, hbc⟩ := h
  classical
  let s : X ≃ₜ X := discreteHomeomorph (Equiv.swap b c)
  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out a a
  have hs_eq : s = Homeomorph.refl X := (huniq s hsa).trans (huniq (Homeomorph.refl X) rfl).symm
  have hsb : s b = b := congrArg (fun k : X ≃ₜ X ↦ k b) hs_eq
  change Equiv.swap b c b = b at hsb
  rw [Equiv.swap_apply_left] at hsb
  exact hbc hsb.symm

/-- Every uniquely homogeneous discrete space has at most 2 points, hence has an abelian
homeomorphism group. -/
theorem discrete_uniquelyHomogeneous_abelian [DiscreteTopology X] [UniquelyHomogeneousSpace X] :
    AbelianHomeomorphismGroup X := by
  refine abelian_of_le_two fun a b c ↦ ?_
  by_contra h
  push Not at h
  obtain ⟨hab, hac, hbc⟩ := h
  classical
  let s : X ≃ₜ X := discreteHomeomorph (Equiv.swap b c)
  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out a a
  have hs_eq : s = Homeomorph.refl X := (huniq s hsa).trans (huniq (Homeomorph.refl X) rfl).symm
  have hsb : s b = b := congrArg (fun k : X ≃ₜ X ↦ k b) hs_eq
  change Equiv.swap b c b = b at hsb
  rw [Equiv.swap_apply_left] at hsb
  exact hbc hsb.symm

/-- A discrete space with the homeomorphism fixed-point property has at most one point. -/
theorem discrete_hfpp_subsingleton [DiscreteTopology X] [HomeomorphismFixedPointProperty X] :
    Subsingleton X := by
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial] at hnot
  by_cases hfin : Finite X
  · have : Fintype X := Fintype.ofFinite X
    have hcard : 2 ≤ Fintype.card X := Fintype.one_lt_card
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let rot : Equiv.Perm (Fin (Fintype.card X)) :=
      Equiv.addRight (⟨1, by omega⟩ : Fin (Fintype.card X))
    let h : X ≃ₜ X := discreteHomeomorph (e.trans (rot.trans e.symm))
    obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out h
    have h1 : rot (e x) = e x := by
      have := congrArg e hx
      simpa [h, discreteHomeomorph] using this
    have h4 : (⟨1, by omega⟩ : Fin (Fintype.card X)) = 0 := add_eq_left.1 h1
    have h5 : (1 : ℕ) = 0 := congrArg Fin.val h4
    omega
  · rw [not_finite_iff_infinite] at hfin
    have hcard : Cardinal.mk (X × Bool) = Cardinal.mk X := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_bool]
      simp only [Cardinal.lift_ofNat]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk X)
        (le_trans (by norm_num : (2 : Cardinal) ≤ Cardinal.aleph0) (Cardinal.aleph0_le_mk X))
        (by norm_num)
    obtain ⟨e⟩ := Cardinal.eq.1 hcard
    let swapBool : Equiv.Perm (X × Bool) :=
      { toFun := fun p ↦ (p.1, !p.2)
        invFun := fun p ↦ (p.1, !p.2)
        left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
        right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
    let h : X ≃ₜ X := discreteHomeomorph (e.symm.trans (swapBool.trans e))
    obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out h
    have h1 : swapBool (e.symm x) = e.symm x := by
      have := congrArg e.symm hx
      simpa [h, discreteHomeomorph] using this
    have h2 : !(e.symm x).2 = (e.symm x).2 := by
      simpa [swapBool] using congrArg Prod.snd h1
    cases hb : (e.symm x).2 <;> simp [hb] at h2

/-- A strongly 2-homogeneous `T₀` space with an abelian homeomorphism group is discrete (of size
at most 2). -/
theorem stronglyTwoHomogeneous_abelian_t0_discrete [StronglyTwoHomogeneousSpace X]
    [AbelianHomeomorphismGroup X] [T0Space X] : DiscreteTopology X := by
  have hfin : Finite X := by
    refine finite_of_le_two fun a b c ↦ ?_
    by_contra h
    push Not at h
    obtain ⟨hab, hac, hbc⟩ := h
    obtain ⟨f, hf1, hf2⟩ := StronglyTwoHomogeneousSpace.out a b b a hab hab.symm
    obtain ⟨g, hg1, hg2⟩ := StronglyTwoHomogeneousSpace.out a b a c hab hac
    have hcomm := congrArg (fun k : X ≃ₜ X ↦ k a) (AbelianHomeomorphismGroup.out f g)
    change g (f a) = f (g a) at hcomm
    rw [hf1, hg2, hg1, hf1] at hcomm
    exact hbc hcomm.symm
  have : BihomogeneousSpace X := stronglyTwoHomogeneous_bihomogeneous
  have : HomogeneousSpace X := PolishSpaces.bihomogeneous_homogeneous
  exact finite_t0_homogeneous_discrete

/-- A strongly 2-homogeneous, uniquely homogeneous `T₀` space is discrete (of size at most 2). -/
theorem stronglyTwoHomogeneous_uniquelyHomogeneous_t0_discrete [StronglyTwoHomogeneousSpace X]
    [UniquelyHomogeneousSpace X] [T0Space X] : DiscreteTopology X := by
  have hfin : Finite X := by
    refine finite_of_le_two fun a b c ↦ ?_
    by_contra h
    push Not at h
    obtain ⟨hab, hac, hbc⟩ := h
    obtain ⟨g, hg1, hg2⟩ := StronglyTwoHomogeneousSpace.out a b a c hab hac
    obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out a a
    have hg_eq : g = Homeomorph.refl X :=
      (huniq g hg1).trans (huniq (Homeomorph.refl X) rfl).symm
    rw [hg_eq] at hg2
    exact hbc hg2
  have : HomogeneousSpace X := uniquelyHomogeneous_homogeneous
  exact finite_t0_homogeneous_discrete

/-- A strongly locally homogeneous `T₀` space with an abelian homeomorphism group is discrete (of
size at most 2). -/
theorem slh_abelian_t0_discrete [StronglyLocallyHomogeneousSpace X]
    [AbelianHomeomorphismGroup X] [T0Space X] : DiscreteTopology X := by
  -- Step 1: X must be T₁.
  have ht1 : T1Space X := by
    refine ⟨fun x ↦ ?_⟩
    suffices closure ({x} : Set X) = {x} by
      rw [← this]
      exact isClosed_closure
    ext y
    constructor
    · intro hy
      by_contra hyx
      have hne : y ≠ x := hyx
      -- `y ∈ closure {x}` means every open set containing `y` contains `x`.
      obtain ⟨U, hUo, hyU, _, hU⟩ := StronglyLocallyHomogeneousSpace.out y univ isOpen_univ trivial
      have hxU : x ∈ U := by
        have := mem_closure_iff.1 hy U hUo hyU
        obtain ⟨z, hzU, hzx⟩ := this
        exact (mem_singleton_iff.1 hzx) ▸ hzU
      obtain ⟨h₁, h₁yx, h₁fix⟩ := hU y hyU x hxU
      let z := h₁ x
      have hzx : z ≠ x := fun h ↦ hne (h₁.injective (h₁yx.trans h.symm))
      have hzU : z ∈ U := by
        by_contra hznot
        have h1 : h₁ z = z := h₁fix z hznot
        have h2 : h₁ z = h₁ x := h1
        exact hzx (h₁.injective h2)
      have hx_in_cl_z : x ∈ closure ({z} : Set X) := by
        have : h₁ y ∈ closure ({h₁ x} : Set X) := by
          rw [← image_singleton, ← h₁.image_closure]
          exact ⟨y, hy, rfl⟩
        simpa [h₁yx, z] using this
      -- Since X is T₀ and y ∈ closure {x} with y ≠ x, we have x ∉ closure {y}.
      have hx_not_cly : x ∉ closure ({y} : Set X) := by
        intro hx_cly
        have h1 : x ⤳ y := specializes_iff_mem_closure.2 hy
        have h2 : y ⤳ x := specializes_iff_mem_closure.2 hx_cly
        exact hne (h1.antisymm h2).eq.symm
      let W := U ∩ (closure ({y} : Set X))ᶜ
      have hWo : IsOpen W := hUo.inter isClosed_closure.isOpen_compl
      have hxW : x ∈ W := ⟨hxU, hx_not_cly⟩
      obtain ⟨V, hVo, hxV, hVW, hV⟩ := StronglyLocallyHomogeneousSpace.out x W hWo hxW
      have hzV : z ∈ V := by
        obtain ⟨w, hwV, hwz⟩ := mem_closure_iff.1 hx_in_cl_z V hVo hxV
        exact (mem_singleton_iff.1 hwz) ▸ hwV
      have hy_not_V : y ∉ V := fun hyV ↦ (hVW hyV).2 (subset_closure (mem_singleton y))
      obtain ⟨h₂, h₂xz, h₂fix⟩ := hV x hxV z hzV
      have h₂y : h₂ y = y := h₂fix y hy_not_V
      have hcomm := congrArg (fun k : X ≃ₜ X ↦ k y) (AbelianHomeomorphismGroup.out h₁ h₂)
      change h₂ (h₁ y) = h₁ (h₂ y) at hcomm
      rw [h₁yx, h₂xz, h₂y, h₁yx] at hcomm
      exact hzx hcomm
    · intro hy
      exact subset_closure hy
  -- Step 2: Every point of X is isolated.
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  by_contra hnot_iso
  obtain ⟨U, hUo, haU, _, hU⟩ := StronglyLocallyHomogeneousSpace.out a univ isOpen_univ trivial
  have hex_c : ∃ c ∈ U, c ≠ a := by
    by_contra hall
    push Not at hall
    have hUa : U = {a} := Subset.antisymm (fun x hx ↦ mem_singleton_iff.2 (hall x hx))
      (singleton_subset_iff.2 haU)
    exact hnot_iso (hUa ▸ hUo)
  obtain ⟨c, hcU, hca⟩ := hex_c
  let W := U \ {c}
  have hWo : IsOpen W := hUo.sdiff isClosed_singleton
  have haW : a ∈ W := ⟨haU, hca.symm⟩
  obtain ⟨V, hVo, haV, hVW, hV⟩ := StronglyLocallyHomogeneousSpace.out a W hWo haW
  have hex_b : ∃ b ∈ V, b ≠ a := by
    by_contra hall
    push Not at hall
    have hVa : V = {a} := Subset.antisymm (fun x hx ↦ mem_singleton_iff.2 (hall x hx))
      (singleton_subset_iff.2 haV)
    exact hnot_iso (hVa ▸ hVo)
  obtain ⟨b, hbV, hba⟩ := hex_b
  have hc_not_V : c ∉ V := fun hcV ↦ (hVW hcV).2 rfl
  obtain ⟨f, hfab, hffix⟩ := hV a haV b hbV
  obtain ⟨g, hgac, _⟩ := hU a haU c hcU
  have hfc : f c = c := hffix c hc_not_V
  have hcomm := congrArg (fun k : X ≃ₜ X ↦ k a) (AbelianHomeomorphismGroup.out f g)
  change g (f a) = f (g a) at hcomm
  rw [hfab, hgac, hfc] at hcomm
  exact hba (g.injective (hcomm.trans hgac.symm))

/-- A strongly locally homogeneous, uniquely homogeneous `T₀` space is discrete
(of size at most 2). -/
theorem slh_uniquelyHomogeneous_t0_discrete [StronglyLocallyHomogeneousSpace X]
    [UniquelyHomogeneousSpace X] [T0Space X] : DiscreteTopology X := by
  have : HomogeneousSpace X := uniquelyHomogeneous_homogeneous
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  by_cases hsub : Subsingleton X
  · exact isOpen_discrete _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₁, x₂, hxne⟩ := hsub
    -- Since X is T₀ and nontrivial, there is a nonempty proper open set W₀.
    have hex_prop : ∃ x₀ : X, ∃ W₀ : Set X, IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ≠ univ := by
      have hpair := (t0Space_iff_exists_isOpen_xor_mem X).1 inferInstance
      rcases hpair hxne with ⟨W, hWo, hxor⟩
      rcases hxor with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨x₁, W, hWo, h1, fun hW ↦ h2 (hW ▸ mem_univ x₂)⟩
      · exact ⟨x₂, W, hWo, h2, fun hW ↦ h1 (hW ▸ mem_univ x₁)⟩
    obtain ⟨x₀, W₀, hW₀o, hx₀W₀, hW₀ne⟩ := hex_prop
    obtain ⟨h₀, hh₀⟩ := HomogeneousSpace.out x₀ a
    let W := h₀ '' W₀
    have hWo : IsOpen W := h₀.isOpenMap W₀ hW₀o
    have haW : a ∈ W := ⟨x₀, hx₀W₀, hh₀⟩
    have hWne : W ≠ univ := by
      intro hW
      apply hW₀ne
      ext z
      have hz : h₀ z ∈ W := hW ▸ mem_univ (h₀ z)
      obtain ⟨w, hw, hweq⟩ := hz
      simpa [h₀.injective hweq] using hw
    obtain ⟨U, hUo, haU, hUW, hU⟩ := StronglyLocallyHomogeneousSpace.out a W hWo haW
    have hex_out : ∃ z : X, z ∉ U := by
      by_contra hall
      push Not at hall
      exact hWne (eq_univ_iff_forall.2 fun z ↦ hUW (hall z))
    obtain ⟨z, hzU⟩ := hex_out
    have hUa : U = {a} := by
      ext b
      constructor
      · intro hbU
        obtain ⟨k, hkab, hkfix⟩ := hU a haU b hbU
        have hkz : k z = z := hkfix z hzU
        obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out z z
        have hk_eq : k = Homeomorph.refl X :=
          (huniq k hkz).trans (huniq (Homeomorph.refl X) rfl).symm
        rw [hk_eq] at hkab
        exact mem_singleton_iff.2 hkab.symm
      · intro hb
        exact (mem_singleton_iff.1 hb) ▸ haU
    exact hUa ▸ hUo

/-- A disconnected strongly 2-homogeneous space is totally separated (hence Hausdorff). -/
theorem stronglyTwoHomogeneous_not_connected_totallySeparated [StronglyTwoHomogeneousSpace X]
    (hnc : ¬PreconnectedSpace X) : TotallySeparatedSpace X := by
  have hex_clopen : ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ Uᶜ.Nonempty := by
    by_contra hnone
    push Not at hnone
    have hcl : ∀ U : Set X, IsClopen U → U = ∅ ∨ U = univ := fun U hU ↦ by
      by_cases h1 : U.Nonempty
      · by_cases h2 : Uᶜ.Nonempty
        · exact absurd h2 (by
            have := hnone U hU h1
            rwa [Set.not_nonempty_iff_eq_empty])
        · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h2
          exact Or.inr h2
      · rw [not_nonempty_iff_eq_empty] at h1
        exact Or.inl h1
    exact hnc ((preconnectedSpace_iff_clopen (α := X)).2 hcl)
  obtain ⟨U, hUcl, ⟨a, haU⟩, ⟨b, hbU⟩⟩ := hex_clopen
  have hab : a ≠ b := fun h ↦ hbU (h ▸ haU)
  refine ⟨fun x _ y _ hxy ↦ ?_⟩
  obtain ⟨h, hx, hy⟩ := StronglyTwoHomogeneousSpace.out x y a b hxy hab
  refine ⟨h ⁻¹' U, h ⁻¹' Uᶜ, hUcl.isOpen.preimage h.continuous,
    hUcl.isClosed.isOpen_compl.preimage h.continuous, ?_, ?_, ?_, ?_⟩
  · change h x ∈ U; rwa [hx]
  · change h y ∈ Uᶜ; rwa [hy]
  · intro z _
    by_cases hz : h z ∈ U
    · exact Or.inl hz
    · exact Or.inr hz
  · exact Disjoint.preimage h disjoint_compl_right

/-- A strongly 2-homogeneous space that is not path-connected must be totally path-disconnected. -/
theorem stronglyTwoHomogeneous_not_pathPreconnected_totallyPathDisconnected
    [StronglyTwoHomogeneousSpace X] (hnp : ¬PathPreconnectedSpace X) :
    TotallyPathDisconnectedSpace X := by
  by_contra hntpd
  have h1 : ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ Joined x₁ x₂ := by
    by_contra hall
    push Not at hall
    apply hntpd
    refine ⟨fun x y hxy ↦ ?_⟩
    by_contra hne
    exact hall x y hne hxy
  have h2 : ∃ y₁ y₂ : X, ¬Joined y₁ y₂ := by
    by_contra hall
    push Not at hall
    exact hnp ⟨hall⟩
  obtain ⟨x₁, x₂, hxne, hxj⟩ := h1
  obtain ⟨y₁, y₂, hynj⟩ := h2
  have hyne : y₁ ≠ y₂ := fun h ↦ hynj (h ▸ Joined.refl y₁)
  obtain ⟨h, h1, h2⟩ := StronglyTwoHomogeneousSpace.out x₁ x₂ y₁ y₂ hxne hyne
  exact hynj (h1 ▸ h2 ▸ hxj.map h.continuous)

/-- Every connected, `T₁`, strongly locally homogeneous space that is not totally path-disconnected
is path-connected. -/
theorem slh_t1_connected_not_totallyPathDisconnected_pathPreconnected
    [StronglyLocallyHomogeneousSpace X] [T1Space X] [PreconnectedSpace X]
    (hntpd : ¬TotallyPathDisconnectedSpace X) : PathPreconnectedSpace X := by
  have hex : ∃ a b : X, a ≠ b ∧ Joined a b := by
    by_contra hall
    push Not at hall
    apply hntpd
    refine ⟨fun x y hxy ↦ ?_⟩
    by_contra hne
    exact hall x y hne hxy
  obtain ⟨a, b, hab, hjab⟩ := hex
  let P : Set X := {x : X | Joined a x}
  have haP : a ∈ P := Joined.refl a
  have hbP : b ∈ P := hjab
  have hPo : IsOpen P := by
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    obtain ⟨q, hqP, hqp⟩ : ∃ q ∈ P, q ≠ p := by
      by_cases hpa : p = a
      · exact ⟨b, hbP, hpa ▸ hab.symm⟩
      · exact ⟨a, haP, Ne.symm hpa⟩
    obtain ⟨U, hUo, hpU, hUW, hU⟩ :=
      StronglyLocallyHomogeneousSpace.out p ({q}ᶜ) isClosed_singleton.isOpen_compl
        (by simpa using hqp.symm)
    refine mem_nhds_iff.2 ⟨U, fun y hyU ↦ ?_, hUo, hpU⟩
    obtain ⟨h, hpy, hfix⟩ := hU p hpU y hyU
    have hq_not : q ∉ U := fun hqU ↦ hUW hqU rfl
    have hhq : h q = q := hfix q hq_not
    have hjpq : Joined p q := hp.symm.trans hqP
    have hjyq : Joined y q := hpy ▸ hhq ▸ hjpq.map h.continuous
    exact hqP.trans hjyq.symm
  have hPc : IsClosed P := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
    -- Since `w ∉ P` and `a ∈ P`, we have `w ≠ a`.
    have hwa : w ≠ a := fun h ↦ hw (h ▸ haP)
    obtain ⟨U, hUo, hwU, hUW, hU⟩ :=
      StronglyLocallyHomogeneousSpace.out w ({a}ᶜ) isClosed_singleton.isOpen_compl
        (by simpa using hwa)
    refine mem_nhds_iff.2 ⟨U, fun y hyU hyP ↦ ?_, hUo, hwU⟩
    obtain ⟨h, hyw, hfix⟩ := hU y hyU w hwU
    have ha_not : a ∉ U := fun haU ↦ hUW haU rfl
    have hha : h a = a := hfix a ha_not
    have hjaw : Joined a w := hha ▸ hyw ▸ hyP.map h.continuous
    exact hw hjaw
  have hPuniv : P = univ :=
    (isClopen_iff.1 ⟨hPc, hPo⟩).resolve_left (Nonempty.ne_empty ⟨a, haP⟩)
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ P := hPuniv ▸ mem_univ x
  have hy : y ∈ P := hPuniv ▸ mem_univ y
  exact hx.symm.trans hy

/-- A uniquely homogeneous space with the homeomorphism fixed-point property has at most one
point. -/
theorem uniquelyHomogeneous_hfpp_subsingleton [UniquelyHomogeneousSpace X]
    [HomeomorphismFixedPointProperty X] : Subsingleton X := by
  have hrig : RigidSpace X := by
    refine ⟨fun h ↦ ?_⟩
    obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out h
    obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out x x
    exact (huniq h hx).trans (huniq (Homeomorph.refl X) rfl).symm
  have : HomogeneousSpace X := uniquelyHomogeneous_homogeneous
  exact PolishSpaces.homogeneous_rigid_subsingleton

/-- A space admitting a topological group structure with the homeomorphism fixed-point property
has at most one point. -/
theorem admitsGroup_hfpp_subsingleton [AdmitsTopologicalGroupStructure X]
    [HomeomorphismFixedPointProperty X] : Subsingleton X := by
  obtain ⟨_, _⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  refine ⟨fun a b ↦ ?_⟩
  by_contra hab
  let c : X := a * b⁻¹
  have hc : c ≠ 1 := fun h ↦ hab (mul_inv_eq_one.1 h)
  let h : X ≃ₜ X := Homeomorph.mulLeft c
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out h
  have : c = 1 := mul_eq_right.1 hx
  exact hc this

/-! ### Arens's theorem and compact-open topological homeomorphism groups -/

/-- Arens's theorem (1946): for every compact Hausdorff space `X`, `Homeo(X)` with the compact-open
topology is a topological group. -/
theorem compact_t2_compactOpenHomeoGroup [CompactSpace X] [T2Space X] :
    CompactOpenHomeoGroup X := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  refine ⟨?_, ?_⟩
  · -- Composition `(f, g) ↦ f.trans g` is continuous via `ContinuousMap.continuous_comp'`.
    rw [continuous_induced_rng]
    have h1 : Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦
        (p.1.asContinuousMap, p.2.asContinuousMap)) := by
      have hcoe : Continuous (Homeomorph.asContinuousMap :
          (X ≃ₜ X) → C(X, X)) :=
        continuous_induced_dom
      exact (hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd)
    have h2 : Continuous (fun q : C(X, X) × C(X, X) ↦ q.2.comp q.1) :=
      ContinuousMap.continuous_comp'
    convert h2.comp h1 using 1
    funext ⟨f, g⟩
    ext x
    rfl
  · -- Inversion `f ↦ f.symm`: preimage of `S(K, U)` is `S(Uᶜ, Kᶜ)`.
    rw [continuous_induced_rng]
    change Continuous (fun f : X ≃ₜ X ↦ f.symm.asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hUo, rfl⟩
    have hUc_compact : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
    have hKc_open : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have heq : (fun f : X ≃ₜ X ↦ f.symm.asContinuousMap) ⁻¹' {g : C(X, X) | MapsTo g K U} =
        Homeomorph.asContinuousMap ⁻¹' {g : C(X, X) | MapsTo g Uᶜ Kᶜ} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · intro hf x hxU hfxK
        exact hxU (by simpa using hf hfxK)
      · intro hf y hyK
        by_contra hfyU
        have h1 : f (f.symm y) ∈ Kᶜ := hf hfyU
        rw [f.apply_symm_apply] at h1
        exact h1 hyK
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hUc_compact hKc_open).preimage
      continuous_induced_dom

/-- For every `T₁` space with a finite homeomorphism group, `Homeo(X)` with the compact-open
topology is discrete, hence a topological group. -/
theorem t1_finiteHomeo_compactOpenHomeoGroup [T1Space X] [FiniteHomeomorphismGroup X] :
    CompactOpenHomeoGroup X := by
  have := FiniteHomeomorphismGroup.out (X := X)
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have ht1 : T1Space (X ≃ₜ X) := by
    refine t1Space_iff_exists_open.2 fun f g hfg ↦ ?_
    have hex : ∃ x : X, f x ≠ g x := by
      by_contra hall
      push Not at hall
      exact hfg (Homeomorph.ext hall)
    obtain ⟨x, hx⟩ := hex
    let W : Set (X ≃ₜ X) :=
      Homeomorph.asContinuousMap ⁻¹' {k : C(X, X) | MapsTo k {x} ({g x}ᶜ)}
    refine ⟨W, (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton
      isClosed_singleton.isOpen_compl).preimage continuous_induced_dom, ?_, ?_⟩
    · simpa [W, MapsTo] using hx
    · simp [W, MapsTo]
  have : DiscreteTopology (X ≃ₜ X) := Finite.instDiscreteTopology
  exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- For every finite `T₀` space, `Homeo(X)` with the compact-open topology is discrete, hence a
topological group. -/
theorem finite_t0_compactOpenHomeoGroup [Finite X] [T0Space X] : CompactOpenHomeoGroup X := by
  have hfin : Finite (X ≃ₜ X) := finite_finiteHomeomorphismGroup.out
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have ht1 : T1Space (X ≃ₜ X) := by
    refine t1Space_iff_exists_open.2 fun f g hfg ↦ ?_
    -- If `g x ⤳ f x` for all `x`, then `g.symm.trans f` satisfies `y ⤳ (g.symm.trans f) y`
    -- for all `y`, forcing `g.symm.trans f = refl`, i.e. `f = g`.
    have hex : ∃ x : X, ¬(g x ⤳ f x) := by
      by_contra hall
      push Not at hall
      have hle : ∀ y : X, y ⤳ (g.symm.trans f) y := fun y ↦ by
        have := hall (g.symm y)
        simpa using this
      have heq : g.symm.trans f = Homeomorph.refl X :=
        eq_refl_of_forall_specializes_of_finite (g.symm.trans f) hle
      apply hfg
      ext x
      have := congrArg (fun k : X ≃ₜ X ↦ k (g x)) heq
      simpa using this
    obtain ⟨x, hns⟩ := hex
    rw [specializes_iff_forall_open] at hns
    push Not at hns
    obtain ⟨U, hUo, hfxU, hgxU⟩ := hns
    let W : Set (X ≃ₜ X) := Homeomorph.asContinuousMap ⁻¹' {k : C(X, X) | MapsTo k {x} U}
    refine ⟨W, (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hUo).preimage
      continuous_induced_dom, ?_, ?_⟩
    · simpa [W, MapsTo] using hfxU
    · simpa [W, MapsTo] using hgxU
  have : DiscreteTopology (X ≃ₜ X) := Finite.instDiscreteTopology
  exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩

end TopologyByExample.HomeoGroups
