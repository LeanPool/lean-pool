/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.SchmidtShortDualVector
public import LeanPool.OrdinaryChowla.Sieve.Harmonic
public import LeanPool.OrdinaryChowla.Sieve.RecurrenceCost
public import Mathlib.Data.Finset.Functor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One exceptional set for a finite list of coefficients

The list may vary with all scales. The estimates are uniform in its
members and pay only the cardinality of the list.
-/

@[expose] public section
noncomputable section

/-! ## OAI's inverse Weyl inequality on a monomial -/

section

open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

theorem monomial_identity (N j : ℕ) (x : ℝ) :
    polynomialExponentialSum (C x * X ^ j) N =
      harmonicSum (fun _ => 1) N j x := by
  unfold polynomialExponentialSum harmonicSum
  symm
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hl, hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_mul, eval_C, eval_pow, eval_X, Int.cast_natCast,
      Complex.ofReal_one, one_mul, ePhase]

theorem monomial_bound {j D P : ℕ} (hj : 0 < j) (hd : 0 < D) (hp : 0 < P)
    (hw : weylBudget (j - 1) (32 * D) ≤ P) :
    MonomialBound j P D (weylBudget (j - 1) (32 * D)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x hx
  rw [← monomial_identity] at hx
  obtain ⟨q, hq, hq', a, ha⟩ := polynomial_weyl_inverse k (C x * X ^ (k + 1))
    (show 2 ≤ 32 * D by omega) (natDegree_C_mul_X_pow_le _ _) (show 0 < 2 * P by positivity)
      (hw.trans (show P ≤ 2 * P by omega)) hx
  refine ⟨q, hq, hq', a, ?_⟩
  rw [coeff_C_mul_X_pow, ite_eq_left rfl, le_div_iff₀ (by positivity)] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show P ≤ 2 * P by omega)) _) (abs_nonneg _)).trans ha

end Chowla.Sieve

end

/-! ## Polynomial recurrence on a dyadic band of primes

At each fixed degree the denominator bound and the loss in the
conclusion are polynomial in reciprocal density. The original input
tolerance survives even if it is much smaller than an inverse
polynomial. The only size condition on the prime scale is stated
explicitly.
-/

section

open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P T U V : ℕ}

theorem Recurs.mono (h : Recurs j P T U) (hu : U ≤ V) :
    Recurs j P T V := by
  intro α η hη hv S hs hc hnear
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hη
  obtain ⟨b, hb, hb', a, ha⟩ := h α η hη (he.trans hv) S hs hc hnear
  exact ⟨b, hb, hb'.trans hu, a, ha.trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- Main prime recurrence theorem in the single-degree form. -/
theorem prime_recurrence (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2 ^ (T ^ d) ≤ P →
      ∀ α η : ℝ, 0 ≤ η → (T : ℝ) ^ d * η ≤ 1 →
        ∀ S ⊆ primes P, (primes P).card ≤ T * S.card →
          (∀ p ∈ S, Near η (α * (p : ℝ) ^ j)) →
            ∃ b : ℕ, 0 < b ∧ b ≤ T ^ d ∧ Near ((T : ℝ) ^ d * η / (P : ℝ) ^ j) (b * α) := by
  simpa only [Recurs, Nat.cast_pow] using
    recurrence_of_monomial j hj (fun hd hp hw => monomial_bound hj hd hp hw)

/-- One exponent and one density cutoff suffice for every degree
between 1 and J. -/
theorem prime_recurrence_uniform (J : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2 ^ (T ^ d) ≤ P →
      ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T (T ^ d) := by
  induction J with
  | zero => exact ⟨1, by decide, Eventually.of_forall fun _ _ _ _ h h' => by omega⟩
  | succ J ih =>
    obtain ⟨a, ha, hold⟩ := ih
    obtain ⟨b, _, hnew⟩ := recurrence_of_monomial (J + 1) (Nat.succ_pos _)
      (fun hd hp hw => monomial_bound (Nat.succ_pos _) hd hp hw)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hold, hnew] with T ht h1 h2
    intro P hp j hj hj'
    rcases lt_or_eq_of_le hj' with he | rfl
    · have hu := Nat.pow_le_pow_right ht (le_max_left a b)
      exact (h1 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)
        j hj (by omega)).mono hu
    · have hu := Nat.pow_le_pow_right ht (le_max_right a b)
      exact (h2 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)).mono hu

/-- For one coefficient the implication fails on at most a 1/T fraction
of the band. -/
theorem Recurs.exceptional (h : Recurs j P T U) (α η : ℝ) (hη : 0 ≤ η)
    (hu : U * η ≤ 1) :
    ∃ E ⊆ primes P, T * E.card ≤ (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Near η (α * (p : ℝ) ^ j) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η / (P : ℝ) ^ j) (b * α) := by
  classical
  let S := (primes P).filter fun p : ℕ => Near η (α * (p : ℝ) ^ j)
  by_cases hc : (primes P).card ≤ T * S.card
  · refine ⟨∅, empty_subset _, by simp, fun _ _ _ _ => ?_⟩
    exact h α η hη hu S (filter_subset _ _) hc (fun _ hn => (mem_filter.mp hn).2)
  · exact ⟨S, filter_subset _ _, (lt_of_not_ge hc).le,
      fun _ hp he hh => False.elim (he (mem_filter.mpr ⟨hp, hh⟩))⟩

end Chowla.Sieve

end

open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {ι : Type*} {P T U J : ℕ}

theorem recurrence_list (I : Finset ι) (j : ι → ℕ) (α η : ι → ℝ)
    (hrec : ∀ i ∈ I, Recurs (j i) P T U)
    (hη : ∀ i ∈ I, 0 ≤ η i) (hu : ∀ i ∈ I, U * η i ≤ 1) :
    ∃ E ⊆ primes P, T * E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (η i) (α i * (p : ℝ) ^ (j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η i / (P : ℝ) ^ (j i)) (b * α i) := by
  classical
  choose! E he hm hr using fun i hi =>
    (hrec i hi).exceptional (α i) (η i) (hη i hi) (hu i hi)
  refine ⟨I.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact he i hi hp'
  · calc
      _ ≤ T * ∑ i ∈ I, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, T * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (primes P).card := sum_le_sum hm
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro p hp hbad i hi
    exact hr i hi p hp fun h => hbad (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- Clearing the small scale H in each coefficient changes the final
tolerance to the corresponding power of the product PH. -/
theorem recurrence_dilated (I : Finset ι) (j : ι → ℕ) (α : ι → ℝ)
    (hrec : ∀ n : ℕ, 0 < n → n ≤ J → Recurs n P T U)
    (hj : ∀ i ∈ I, 0 < j i ∧ j i ≤ J)
    {Q H : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U * Q ≤ H) :
    ∃ E ⊆ primes P, T * E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (Q / H ^ (j i)) (α i * (p : ℝ) ^ (j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * Q / (P * H) ^ (j i)) (b * α i) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsmall (i) (hi : i ∈ I) : U * (Q / H ^ (j i)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hu.trans (le_self_pow₀ hH (hj i hi).1.ne')
  obtain ⟨E, hs, he, h⟩ := recurrence_list I j α (fun i => Q / H ^ (j i))
    (fun i hi => hrec _ (hj i hi).1 (hj i hi).2) (fun _ _ => by positivity) hsmall
  refine ⟨E, hs, he, fun p hp hp' i hi hn => ?_⟩
  obtain ⟨b, hb, hb', ht⟩ := h p hp hp' i hi hn
  refine ⟨b, hb, hb', ?_⟩
  rw [mul_pow, mul_comm ((P : ℝ) ^ (j i)), ← div_div, mul_div_assoc]
  exact ht

end Chowla.Sieve
