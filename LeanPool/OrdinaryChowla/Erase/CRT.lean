/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-! # Independent residues of a complete period

The explicit map from a complete interval to the product of residue spaces
lets us use the ordinary counting measure on both sides.
-/

@[expose] public section
open Finset
namespace Chowla.Erase

/-- Product of the primes in the given set. -/
def modulus (S : Finset ℕ) := ∏ p ∈ S, p

variable {S : Finset ℕ}

lemma modulus_pos (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero))

lemma dvd_modulus {p : ℕ} (h : p ∈ S) : p ∣ modulus S :=
  Finset.dvd_prod_of_mem (fun n => n) h

/-- The residue vector, indexed by membership in the prime set. -/
def residues (hp : ∀ p ∈ S, Nat.Prime p) (x : Fin (modulus S)) (p : S) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hp _ p.property).pos⟩

theorem residues_bijective (hp : ∀ p ∈ S, Nat.Prime p) :
    Function.Bijective (residues hp) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro y
    let a : ℕ → ℕ := fun p => if h : p ∈ S then (y ⟨p, h⟩).val else 0
    have hn : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
    have hc : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne
    let z := Nat.chineseRemainderOfFinset a id S hn hc
    refine ⟨⟨z.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hc⟩, ?_⟩
    funext p
    apply Fin.ext
    have he : z.val % p.val = a p.val % p.val := z.property p.val p.property
    change z.val % p.val = (y p).val
    rw [he]
    simp only [a, dite_eq_left p.property, Nat.mod_eq_of_lt (y p).isLt]
  · rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort S (fun n => n)).symm

/-- The complete-period sum of a product factors exactly. -/
theorem sum_prod_residues {R : Type*} [CommSemiring R]
    (hp : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ → R) :
    (∑ z ∈ range (modulus S), ∏ p ∈ S, f p (z % p)) =
      ∏ p ∈ S, ∑ r ∈ range p, f p r := by
  let g (p : S) (r : Fin p.val) := f p.val r.val
  calc
    _ = ∑ z : Fin (modulus S), ∏ p ∈ S, f p (z.val % p) :=
      (Fin.sum_univ_eq_sum_range (fun z => ∏ p ∈ S, f p (z % p)) _).symm
    _ = ∑ y : ((p : S) → Fin p.val), ∏ p : S, g p (y p) := by
      refine Fintype.sum_bijective _ (residues_bijective hp) _ _ ?_
      exact fun z => (prod_coe_sort S (fun p => f p (z.val % p))).symm
    _ = ∏ p : S, ∑ r : Fin p.val, g p r := (Fintype.prod_sum g).symm
    _ = ∏ p : S, ∑ r ∈ range p.val, f p.val r :=
      prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (f p.val) p.val
    _ = _ := prod_coe_sort S (fun p => ∑ r ∈ range p, f p r)

end Chowla.Erase
