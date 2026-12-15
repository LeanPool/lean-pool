/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.DedekindDomain.Basic

/-! A lattice lemma for a slow automorphism.
The modulus is taken in the invariant sublattice itself. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Module

variable {V ι : Type} [AddCommGroup V] [Fintype ι] {r M : ℕ}

open Classical in
theorem lattice_collision (e : V →ₗ[ℤ] (ι → ℤ)) (inj : Function.Injective e)
    (rank : Fintype.card ι ≤ r) (W : Submodule ℤ V) (x : Fin (16 ^ r + 1) → W) :
    ∃ i j, i ≠ j ∧ ∃ y : W, x j - x i = (16 : ℤ) • y := by
  let f := e.comp W.subtype
  have fi : Function.Injective f := inj.comp Subtype.val_injective
  have : Module.Finite ℤ W := Module.Finite.of_injective f fi
  have : Module.Free ℤ W := Module.Free.of_equiv (LinearEquiv.ofInjective f fi).symm
  let d := finrank ℤ W
  have dr : d ≤ r := by
    have t := LinearMap.finrank_le_finrank_of_injective (f := f) fi
    rw [finrank_pi] at t
    exact t.trans rank
  have q := (Module.finBasis ℤ W).equivFun
  let color := fun i (k : Fin d) => (q (x i) k : ZMod 16)
  have size : Fintype.card (Fin d → ZMod 16) < Fintype.card (Fin (16 ^ r + 1)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) dr)
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color size
  have dv (k : Fin d) : (16 : ℤ) ∣ q (x j) k - q (x i) k :=
    ((ZMod.intCast_eq_intCast_iff _ _ 16).mp (congrFun eq k)).dvd
  choose b hb using dv
  refine ⟨i, j, ne, q.symm b, q.injective ?_⟩
  rw [map_sub, map_smul, q.apply_symm_apply]
  funext k
  exact (hb k).trans (by rw [Pi.smul_apply, smul_eq_mul])

open Classical in
theorem equal_powers_fixed (T : Module.End ℤ V) (inj : Function.Injective T) {x : V}
    {i j : ℕ} (lt : i < j) (le : j ≤ M) (e : (T ^ i) x = (T ^ j) x) :
    (T ^ M.factorial) x = x := by
  have inj' : Function.Injective (T ^ i) := by
    intro a b h
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate] at h
    exact inj.iterate _ h
  have fix : (T ^ (j - i)) x = x := by
    apply inj'
    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le lt.le, e]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ M)
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, fix]

open Classical in
/-- Integer upper bounds for a rescaled length. A nonzero vector has
length at least two to avoid rounding issues in the last condition. -/
structure SlowBounds (T : Module.End ℤ V) (M : ℕ) where
  /-- The predicate that a lattice element obeys the specified bound. -/
  bound : V → ℕ → Prop
  finite : ∀ x, ∃ n, bound x n
  lower : ∀ x, x ≠ 0 → ∀ n, bound x n → 2 ≤ n
  slow : ∀ x n, bound x n → ∀ i ≤ M, bound ((T ^ i) x) (3 * n)
  divide : ∀ n, 2 ≤ n → ∀ x y z, bound x (3 * n) → bound y (3 * n) →
    x - y = (16 : ℤ) • z → bound z (n - 1)

variable {T : Module.End ℤ V}

open Classical in
theorem lattice_periodic (e : V →ₗ[ℤ] (ι → ℤ)) (inj : Function.Injective e)
    (rank : Fintype.card ι ≤ r) (ti : Function.Injective T) (b : SlowBounds T (16 ^ r))
    (W : Submodule ℤ V) (stable : ∀ x ∈ W, T x ∈ W) (ne : W ≠ ⊥) :
    ∃ x ∈ W, x ≠ 0 ∧ (T ^ (16 ^ r).factorial) x = x := by
  have ex : ∃ n, ∃ x ∈ W, x ≠ 0 ∧ b.bound x n := by
    obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨n, h⟩ := b.finite x
    exact ⟨n, x, hx, nz, h⟩
  let n := Nat.find ex
  obtain ⟨x, hx, nz, bd⟩ := Nat.find_spec ex
  have two : 2 ≤ n := b.lower x nz _ bd
  have mem (i : ℕ) : (T ^ i) x ∈ W := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact stable _ ih
  let v := fun i : Fin (16 ^ r + 1) => (⟨(T ^ i.val) x, mem _⟩ : W)
  obtain ⟨i, j, ne', y, eq⟩ := lattice_collision e inj rank W v
  have a : (T ^ j.val) x - (T ^ i.val) x = (16 : ℤ) • y.val := congrArg Subtype.val eq
  have c := b.divide n two _ _ _ (b.slow _ _ bd j.val (Nat.le_of_lt_succ j.isLt))
    (b.slow _ _ bd i.val (Nat.le_of_lt_succ i.isLt)) a
  have zero : y.val = 0 := by
    by_contra yn
    have bad : n ≤ n - 1 := Nat.find_min' ex ⟨y.val, y.property, yn, c⟩
    omega
  rw [zero, smul_zero] at a
  refine ⟨x, hx, nz,?_⟩
  rcases ne'.lt_or_gt with ij|ji
  · exact equal_powers_fixed T ti ij (Nat.le_of_lt_succ j.isLt) (sub_eq_zero.mp a).symm
  exact equal_powers_fixed T ti ji (Nat.le_of_lt_succ i.isLt) (sub_eq_zero.mp a)

open Classical in
theorem lattice_unipotent (e : V →ₗ[ℤ] (ι → ℤ)) (inj : Function.Injective e)
    (rank : Fintype.card ι ≤ r) (ti : Function.Injective T) (b : SlowBounds T (16 ^ r)) :
    ∃ k : ℕ, (T ^ (16 ^ r).factorial - 1) ^ k = 0 := by
  have : Module.Finite ℤ V := Module.Finite.of_injective e inj
  let D := T ^ (16 ^ r).factorial - 1
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Module.End.eventually_disjoint_ker_pow_range_pow D)
  let W := LinearMap.range (D ^ (n + 1))
  have commuting : Commute T (D ^ (n + 1)) :=
    (((Commute.refl T).pow_right _).sub_right (Commute.one_right T)).pow_right _
  have stable : ∀ x ∈ W, T x ∈ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, by rw [← mul_apply_eq_comp, ← commuting.eq, mul_apply_eq_comp]⟩
  refine ⟨n + 1,?_⟩
  have bot : W = ⊥ := by
    by_contra ne
    obtain ⟨x, hx, nz, fixed⟩ := lattice_periodic e inj rank ti b W stable ne
    have kill : D x = 0 := sub_eq_zero.mpr fixed
    have killed : x ∈ LinearMap.ker (D ^ (n + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, kill, map_zero]
    exact nz (Submodule.disjoint_def.mp (hn (n + 1) (by omega)) _ killed hx)
  exact LinearMap.range_eq_bot.mp bot

end BGT.Gap
