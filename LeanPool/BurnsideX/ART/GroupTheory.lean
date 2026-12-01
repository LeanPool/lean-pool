/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Reduction
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Algebra.Group.Torsion

/-!
# GroupTheory

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- A factorization of an element and of its square fixes the middle in every
positive power. Cancelling the two square expressions gives R*L = b. -/
theorem pow_succ_of_square_smoothing {G : Type*} [Group G] (g L b R : G)
    (hg : g = L * R) (hsquare : g ^ 2 = L * b * R) :
    ∀ N : ℕ, g ^ (N + 1) = L * b ^ N * R := by
  have hmiddle : R * L = b := by
    apply mul_left_cancel (a := L)
    apply mul_right_cancel (b := R)
    calc
      L * (R * L) * R = (L * R) ^ 2 := by simp only [pow_two, mul_assoc]
      _ = g ^ 2 := by rw [hg]
      _ = L * b * R := hsquare
      _ = _ := by simp only [mul_assoc]
  intro N
  induction N with
  | zero => simpa only [Nat.zero_add, pow_one, pow_zero, mul_one] using hg
  | succ N ih =>
    rw [pow_succ, ih, hg, pow_succ]
    calc
      _ = L * b ^ N * (R * L) * R := by simp only [mul_assoc]
      _ = _ := by rw [hmiddle]; simp only [mul_assoc]

/-- Consecutive eventual power identities force conjugacy of their bases.
Cancelling the fixed right context and the common power leaves a conjugacy
equation, without requiring a separate conjugacy assumption. -/
theorem isConj_of_eventual_power_shape {G : Type*} [Group G] (A b W Z : G) (K M₀ : ℕ)
    (hshape : ∀ M, M₀ ≤ M → A ^ M = W * b ^ (M - K) * Z) : IsConj A b := by
  let M := max M₀ K
  have hM := hshape M (le_max_left _ _)
  have hM₁ := hshape (M + 1) ((le_max_left _ _).trans (Nat.le_succ M))
  have hshift : M + 1 - K = (M - K) + 1 := by
    have hKM : K ≤ M := le_max_right _ _
    omega
  have hcalc : A * (W * b ^ (M - K) * Z) =
      (W * b) * (b ^ (M - K) * Z) := by
    calc
      _ = A * A ^ M := by rw [hM]
      _ = A ^ (M + 1) := (pow_succ' A M).symm
      _ = W * b ^ (M + 1 - K) * Z := hM₁
      _ = _ := by rw [hshift, pow_succ']; simp only [mul_assoc]
  have hsem : A * W = W * b := by
    apply mul_right_cancel (b := b ^ (M - K) * Z)
    simpa only [mul_assoc] using hcalc
  apply IsConj.symm
  apply isConj_iff.mpr
  exact ⟨W, (mul_inv_eq_iff_eq_mul).mpr hsem.symm⟩

/-- A commutative free group is cyclic: its free generators must coincide.
This reuses mathlib's free-basis equivalence and cyclicity criterion. -/
theorem isCyclic_of_free_commutative (G : Type*) [Group G] [IsFreeGroup G]
    [IsMulCommutative G] : IsCyclic G := by
  classical
  let e := IsFreeGroup.mulEquiv G
  have hsub : Subsingleton (IsFreeGroup.Generators G) := by
    refine ⟨?_⟩
    intro i j
    apply FreeGroup.eq_of_commute_of_of
    change FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i
    apply e.injective
    simp only [map_mul]
    exact mul_comm' _ _
  have hcyclic : IsCyclic (FreeGroup (IsFreeGroup.Generators G)) :=
    FreeGroup.isCyclic_iff_subsingleton.mpr hsub
  exact e.isCyclic.mp hcyclic

/-- Commuting free-group elements are integer powers of a common element.
The subgroup they generate is commutative, free by Nielsen--Schreier, and hence
cyclic by the preceding existing-API argument. -/
theorem exists_common_zpow_of_commute {α : Type*} (x y : FreeGroup α) (hxy : Commute x y) :
    ∃ z : FreeGroup α, ∃ u v : ℤ, x = z ^ u ∧ y = z ^ v := by
  classical
  let H := Subgroup.closure ({x, y} : Set (FreeGroup α))
  have hpair : ({x, y} : Set (FreeGroup α)).Pairwise Commute := by
    intro a ha b hb _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Commute.refl _
    · exact hxy
    · exact hxy.symm
    · exact Commute.refl _
  let : IsMulCommutative H := Subgroup.isMulCommutative_closure hpair
  let : IsCyclic H := isCyclic_of_free_commutative H
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have hy : y ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨z, hz⟩ := exists_zpow_surjective H
  obtain ⟨u, hu⟩ := hz ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hz ⟨y, hy⟩
  refine ⟨z.val, u, v, ?_, ?_⟩
  · simpa only [Subgroup.coe_zpow] using (congrArg Subtype.val hu).symm
  · simpa only [Subgroup.coe_zpow] using (congrArg Subtype.val hv).symm

/-- In a group with unique roots, commuting with a nonzero power implies
commuting with its base, by injectivity of the power map on a conjugate. -/
theorem commute_of_commute_pow {G : Type*} [Group G] [HasUniqueRoots G]
    (x y : G) (n : ℕ) (hn : n ≠ 0) (h : Commute x (y ^ n)) : Commute x y := by
  have hpow : (x * y * x⁻¹) ^ n = y ^ n := by
    rw [conj_pow, h.eq]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  exact mul_inv_eq_iff_eq_mul.mp (pow_left_injective hn hpow)

/-- In a group with unique square roots, an element conjugate to its inverse
is the identity. Mathlib already supplies unique roots for free groups. -/
theorem eq_one_of_isConj_inv_self {G : Type*} [Group G] [HasUniqueRoots G]
    (a : G) (h : IsConj a a⁻¹) : a = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have hga : g * a = a⁻¹ * g := mul_inv_eq_iff_eq_mul.mp hg
  have hAgA : a * g * a = g := by
    calc
      _ = a * (g * a) := mul_assoc _ _ _
      _ = a * (a⁻¹ * g) := by rw [hga]
      _ = g := mul_inv_cancel_left _ _
  have hpow : (g * a) ^ 2 = g ^ 2 := by
    rw [pow_two, pow_two]
    calc
      _ = g * (a * g * a) := by simp only [mul_assoc]
      _ = g * g := by rw [hAgA]
  have heq : g * a = g := pow_left_injective (by omega : (2 : ℕ) ≠ 0) hpow
  apply mul_left_cancel (a := g)
  simpa only [mul_one] using heq

/-- Rotating a raw word conjugates its free-group element. The existing
take/drop representation of rotation supplies the conjugating prefix. -/
theorem mk_rotate_isConj {α : Type*} (L : List (α × Bool)) (i : ℕ) :
    IsConj (FreeGroup.mk L) (FreeGroup.mk (L.rotate i)) := by
  let P := FreeGroup.mk (L.take (i % L.length))
  let Q := FreeGroup.mk (L.drop (i % L.length))
  have hL : FreeGroup.mk L = P * Q := by
    rw [FreeGroup.mul_mk, List.take_append_drop]
  have hrot : FreeGroup.mk (L.rotate i) = Q * P := by
    rw [List.rotate_eq_drop_append_take_mod, FreeGroup.mul_mk]
  rw [hL, hrot]
  apply isConj_iff.mpr
  exact ⟨P⁻¹, by simp only [inv_inv, inv_mul_cancel_left]⟩

/-- Every element of an increasing union's normal closure uses finitely many
relator ranks. Closure induction tracks one bound through products and inverses. -/
theorem mem_normalClosure_iUnion_iff {G : Type*} [Group G] (s : ℕ → Set G) (x : G) :
    x ∈ Subgroup.normalClosure (⋃ i, s i) ↔
      ∃ r, x ∈ Subgroup.normalClosure (⋃ i ≤ r, s i) := by
  have hmono {i j : ℕ} (hij : i ≤ j) :
      Subgroup.normalClosure (⋃ k ≤ i, s k) ≤
        Subgroup.normalClosure (⋃ k ≤ j, s k) := by
    apply Subgroup.normalClosure_mono
    intro y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hki, hyk⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hki.trans hij, hyk⟩⟩
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, hay⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp ha
      refine ⟨r, ?_⟩
      apply Group.conjugatesOfSet_subset Subgroup.subset_normalClosure
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨a, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, hr⟩⟩, hay⟩
    | one => exact ⟨0, Subgroup.one_mem _⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨i, hi⟩ := iha
      obtain ⟨j, hj⟩ := ihb
      exact ⟨max i j, Subgroup.mul_mem _ (hmono (le_max_left _ _) hi)
        (hmono (le_max_right _ _) hj)⟩
    | inv a ha iha =>
      obtain ⟨r, hr⟩ := iha
      exact ⟨r, Subgroup.inv_mem _ hr⟩
  · rintro ⟨r, hr⟩
    apply Subgroup.normalClosure_mono ?_ hr
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_, hyi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i, hyi⟩

end ART
