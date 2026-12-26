/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Prime powers under a sum constraint

Replace a list of cycle lengths by the maximal prime powers in its least common multiple. The
product becomes the original least common multiple without increasing the sum.
-/

@[expose] public section

namespace FactorBound
open Finset

/-- Retain exactly the maximal positive prime powers in a number. -/
private def powers (n : ℕ) : Finset ℕ :=
  n.primeFactors.image (fun p => p ^ n.factorization p)

private lemma power_ge_two {n q : ℕ} (h : q ∈ powers n) : 2 ≤ q := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  have prime := Nat.prime_of_mem_primeFactors hp
  have nz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact prime.two_le.trans (Nat.le_of_dvd (pow_pos prime.pos _) (dvd_pow_self p nz))

private lemma power_coprime {n q r : ℕ} (hq : q ∈ powers n) (hr : r ∈ powers n)
    (ne : q ≠ r) : q.Coprime r := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hs) (fun h => ne (by rw [h]))

private lemma powers_prod {n : ℕ} (hn : n ≠ 0) : (∏ q ∈ powers n, q) = n := by
  have inj : Set.InjOn (fun p => p ^ n.factorization p) (↑n.primeFactors : Set ℕ) := by
    intro p hp q hq eq
    have nz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    apply Nat.prime_eq_prime_of_dvd_pow (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) (m := n.factorization q)
    change p ^ n.factorization p = q ^ n.factorization q at eq
    rw [← eq]
    exact dvd_pow_self p nz
  rw [powers, prod_image inj]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma sum_le_product (S : Finset ℕ) (large : ∀ q ∈ S, 2 ≤ q) :
    (∑ q ∈ S, q) ≤ ∏ q ∈ S, q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S fresh ih =>
    rw [sum_insert fresh, prod_insert fresh]
    have hq := large q (mem_insert_self _ _)
    have hs : ∀ r ∈ S, 2 ≤ r := fun r hr => large r (mem_insert_of_mem hr)
    by_cases z : S = ∅
    · simp [z]
    obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr z
    have lo : 2 ≤ ∑ x ∈ S, x :=
      (hs r hr).trans (single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hr)
    have bound := ih hs
    have prodlo : 2 ≤ ∏ x ∈ S, x := lo.trans bound
    have h := Nat.mul_le_mul_left (q - 1) prodlo
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at h
    omega

/-- For each prime, a binary lcm takes its exponent from one of the inputs. -/
private lemma powers_lcm {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    powers (x.lcm y) ⊆ powers x ∪ powers y := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  have nz : (x.lcm y).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have pick : (x.lcm y).factorization p = x.factorization p ∨
      (x.lcm y).factorization p = y.factorization p := by
    rw [Nat.factorization_lcm hx hy]
    exact max_choice _ _
  rw [mem_union]
  rcases pick with eq | eq
  · exact Or.inl (mem_image.mpr ⟨p, Finsupp.mem_support_iff.mpr (eq ▸ nz), by rw [eq]⟩)
  · exact Or.inr (mem_image.mpr ⟨p, Finsupp.mem_support_iff.mpr (eq ▸ nz), by rw [eq]⟩)

private lemma powers_sum {t : ℕ} (a : Fin t → ℕ) (ha : ∀ i, 0 < a i)
    (I : Finset (Fin t)) : (∑ q ∈ powers (I.lcm a), q) ≤ ∑ i ∈ I, a i := by
  induction I using Finset.induction_on with
  | empty => simp [powers]
  | @insert i I fresh ih =>
    have h₁ := (ha i).ne'
    have h₂ : I.lcm a ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j _ => (ha j).ne'
    have single := sum_le_product (powers (a i)) (fun _ h => power_ge_two h)
    rw [powers_prod h₁] at single
    rw [Finset.lcm_insert, lcm_eq_nat_lcm, sum_insert fresh]
    calc
      _ ≤ ∑ q ∈ powers (a i) ∪ powers (I.lcm a), q :=
        sum_le_sum_of_subset_of_nonneg (powers_lcm h₁ h₂) (fun _ _ _ => Nat.zero_le _)
      _ ≤ (∑ q ∈ powers (a i), q) + (∑ q ∈ powers (I.lcm a), q) := by
        rw [← sum_union_inter]
        exact Nat.le_add_right _ _
      _ ≤ _ := Nat.add_le_add single ih

/-- A finite lcm admits pairwise coprime factors of no greater total size.
The factors are the maximal prime powers, with the empty product allowed. -/
theorem reduce_cost {t : ℕ} (a : Fin t → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ S : Finset ℕ, (∀ q ∈ S, 2 ≤ q) ∧
      (∀ q ∈ S, ∀ r ∈ S, q ≠ r → q.Coprime r) ∧
      (∑ q ∈ S, q) ≤ (∑ i, a i) ∧ (∏ q ∈ S, q) = Finset.univ.lcm a := by
  refine ⟨powers (Finset.univ.lcm a), fun _ h => power_ge_two h,
    fun _ h _ h' => power_coprime h h', powers_sum a ha univ, ?_⟩
  exact powers_prod (Finset.lcm_ne_zero_iff.mpr fun i _ => (ha i).ne')

end FactorBound
