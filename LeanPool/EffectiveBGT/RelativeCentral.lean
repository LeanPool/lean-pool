/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeAbelian

/-! A finite-index section cannot create a new character on a central
commutator layer. Multiplying both inputs by a common power multiplies
the commutator character by the square of that power. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup
open scoped commutatorElement
open scoped Pointwise

variable {G : Type} [Group G] {K H D A U : Subgroup G} {x y : G}

open Classical in
theorem comm_mem {B : Subgroup G} (a : x ∈ B) (b : y ∈ B) : ⁅x, y⁆ ∈ B :=
  commutator_le_self _ (commutator_mem_commutator a b)

open Classical in
theorem read_conj (f : Characters U) (ax : D ≤ U) (norm : H ≤ Subgroup.normalizer D)
    (test : ∀ t ∈ ⁅D, H⁆, read f t = 0) (hx : x ∈ H) (hy : y ∈ D) :
    read f (x * y * x⁻¹) = read f y := by
  have z : ⁅x, y⁆ ∈ ⁅D, H⁆ := by rw [commutator_comm]; exact commutator_mem_commutator hx hy
  have b := ax ((by rw [commutator_comm]; exact comm_closed norm : ⁅D, H⁆ ≤ D) z)
  have e := read_mul f b (ax hy)
  rw [test _ z, zero_add, commutatorElement_def, inv_mul_cancel_right] at e
  exact e

open Classical in
theorem read_comm_left (f : Characters U) (ax : ⁅A, H⁆ ≤ U) (norm : H ≤ Subgroup.normalizer (⁅A,
    H⁆ : Subgroup G))
    (test : ∀ t ∈ ⁅⁅A, H⁆, H⁆, read f t = 0) (sub : A ≤ H) (hx : x ∈ A)
    (hy : y ∈ H) (n : ℕ) :
    read f ⁅x ^ n, y⁆ = n * read f ⁅x, y⁆ := by
  induction n with
  | zero =>
    simp only [pow_zero, commutatorElement_one_left, CharP.cast_eq_zero, zero_mul,
      read_def f (U.one_mem)]
    exact Characters.one f
  | succ n ih =>
    have l := commutator_mem_commutator hx hy
    have r := commutator_mem_commutator (A.pow_mem hx n) hy
    have g := H.pow_mem (sub hx) n
    have e : ⁅x ^ (n + 1), y⁆ = x ^ n*⁅x, y⁆*(x ^ n)⁻¹*⁅x ^ n, y⁆ := by
      simp only [pow_succ, commutatorElement_def]
      group
    rw [e, read_mul f (ax (conjugate_mem (norm g) l)) (ax r),
      read_conj f ax norm test g l, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

open Classical in
theorem read_comm_right (f : Characters U) (ax : ⁅A, H⁆ ≤ U) (norm : H ≤ Subgroup.normalizer (⁅A,
    H⁆ : Subgroup G))
    (test : ∀ t ∈ ⁅⁅A, H⁆, H⁆, read f t = 0) (hx : x ∈ A)
    (hy : y ∈ H) (n : ℕ) :
    read f ⁅x, y ^ n⁆ = n * read f ⁅x, y⁆ := by
  induction n with
  | zero =>
    simp only [pow_zero, commutatorElement_one_right, CharP.cast_eq_zero, zero_mul,
      read_def f (U.one_mem)]
    exact Characters.one f
  | succ n ih =>
    have l := commutator_mem_commutator hx hy
    have r := commutator_mem_commutator hx (H.pow_mem hy n)
    have g := H.pow_mem hy n
    have e : ⁅x, y ^ (n + 1)⁆ = ⁅x, y ^ n⁆*(y ^ n*⁅x, y⁆*(y ^ n)⁻¹) := by
      simp only [pow_succ, commutatorElement_def]
      group
    rw [e, read_mul f (ax r) (ax (conjugate_mem (norm g) l)),
      read_conj f ax norm test g l, ih, Nat.cast_succ, add_mul, one_mul]

open Classical in
theorem read_comm_zero (f : Characters U) (sub : A ≤ H) (ax : ⁅A, H⁆ ≤ U)
    (norm : H ≤ Subgroup.normalizer (⁅A, H⁆ : Subgroup G)) (inc : U ≤ H) (fi : Covers U H)
    (test : ∀ t ∈ ⁅⁅A, H⁆, H⁆, read f t = 0) :
    ∀ x ∈ ⁅A, H⁆, read f x = 0 := by
  apply read_zero_bracket f ax
  intro x hx y hy
  obtain ⟨p, hp, pow⟩ := fi.power inc
  have a := pow x (sub hx)
  have b := pow y hy
  have z : read f ⁅x ^ p, y ^ p⁆ = 0 := by
    rw [read_def f (comm_mem a b)]
    change Characters.val f ⁅(⟨x ^ p, a⟩ : U), ⟨y ^ p, b⟩⁆ = 0
    simp only [commutatorElement_def, Characters.mul, Characters.inv]; ring
  rw [read_comm_left f ax norm test sub hx (H.pow_mem hy p) p,
    read_comm_right f ax norm test hx hy p] at z
  have t : (p : ℤ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left t)).resolve_left t

open Classical in
theorem sup_form (sub : K ≤ H) (norm : H ≤ Subgroup.normalizer D) (hx : x ∈ K ⊔ D) :
    ∃ d ∈ D, ∃ k ∈ K, x = d * k := by
  rw [sup_eq_closure] at hx
  refine closure_induction (p := fun g _ => ∃ d ∈ D, ∃ k ∈ K, g = d * k) ?_ ?_ ?_ ?_ hx
  · intro a ha
    rcases ha with e|e
    · exact ⟨1, D.one_mem, a, e, (one_mul a).symm⟩
    exact ⟨a, e, 1, K.one_mem, (mul_one a).symm⟩
  · exact ⟨1, D.one_mem, 1, K.one_mem, (one_mul _).symm⟩
  · rintro a b _ _ ⟨d, hd, k, hk, rfl⟩ ⟨e, he, l, hl, rfl⟩
    refine ⟨_, D.mul_mem hd (conjugate_mem (norm (sub hk)) he), _, K.mul_mem hk hl,?_⟩
    group
  rintro a _ ⟨d, hd, k, hk, rfl⟩
  refine ⟨_, conjugate_mem (norm (sub (K.inv_mem hk))) (D.inv_mem hd), _, K.inv_mem hk,?_⟩
  group

open Classical in
theorem central_der (sub : K ≤ H) (inc : D ≤ H) (norm : H ≤ Subgroup.normalizer D) :
    ⁅K ⊔ D, K ⊔ D⁆ ≤ K ⊔ ⁅D, H⁆ := by
  let L := K ⊔ ⁅D, H⁆
  have lb : K ≤ L := le_sup_left
  have rb : ⁅D, H⁆ ≤ L := le_sup_right
  have su : K ⊔ D ≤ H := sup_le sub inc
  have step {k : G} (hk : k ∈ K) {y : G} (hy : y ∈ K ⊔ D) : ⁅k, y⁆ ∈ L := by
    obtain ⟨d, hd, l, hl, rfl⟩ := sup_form sub norm hy
    have c := comm_mem hk hl
    have e : ⁅k, d * l⁆ = ⁅k, d⁆*⁅d,⁅k, l⁆⁆*⁅k, l⁆ := by
      simp only [commutatorElement_def]
      group
    have p : ⁅k, d⁆ ∈ ⁅D, H⁆ := by rw [commutator_comm]; exact commutator_mem_commutator (sub hk) hd
    rw [e]
    exact L.mul_mem (rb (⁅D, H⁆.mul_mem p (commutator_mem_commutator hd (sub c))))
      (lb c)
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨d, hd, k, hk, rfl⟩ := sup_form sub norm ha
  have v := step hk hb
  have t : ⁅k, b⁆ ∈ H := comm_mem (sub hk) (su hb)
  have e : ⁅d * k, b⁆ = ⁅d,⁅k, b⁆⁆*⁅k, b⁆*⁅d, b⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e]
  exact L.mul_mem (L.mul_mem (rb (commutator_mem_commutator hd t)) v)
    (rb (commutator_mem_commutator hd (su hb)))

end BGT.Gap
