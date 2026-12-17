/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.Concentration
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing a divisibility condition

For each possible array evaluate the discrepancy between the weighted
and unweighted prime averages, sliding over the positions of one word.
The complete-period estimate is uniform over all entries of the dictionary.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Erase

/-- Prime divisor weight at the integer `z`. -/
def mark (p z : ℕ) : ℝ := if p ∣ z then (p : ℝ) else 0

lemma mark_nonneg (p z : ℕ) : 0 ≤ mark p z := by
  unfold mark
  split <;> positivity

lemma mark_mod (p z v : ℕ) : mark p (z % p + v) = mark p (z + v) := by
  simp only [mark, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- Exactly one residue is hit. -/
lemma sum_mark {p : ℕ} (hp : 0 < p) (v : ℕ) :
    ∑ z ∈ range p, mark p (z + v) = p := by
  let r := (p - v % p) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hd : p ∣ r + v := by
    rw [Nat.dvd_iff_mod_eq_zero, show r = (p - v % p) % p from rfl,
      Nat.mod_add_mod, ← Nat.add_mod_mod (p - v % p) v p,
      Nat.sub_add_cancel (Nat.mod_lt v hp).le, Nat.mod_self]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [mark, hd]
  · intro z hz hne
    have hnd : ¬ p ∣ z + v := by
      intro hh
      have he : z + v ≡ r + v [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) he).eq_of_lt_of_lt
        (mem_range.mp hz) hr)
    simp [mark, hnd]

lemma sum_mark_comm {p : ℕ} (hp : 0 < p) (z : ℕ) :
    ∑ v ∈ range p, mark p (z + v) = p := by
  simpa only [Nat.add_comm z] using sum_mark hp z

/-- The contribution of one prime and a single row. -/
def row (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ v ∈ range P, ((mark p (z + v) : ℂ) - 1) * a v) / (P : ℂ)

lemma row_mod (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) :
    row P p a (z % p) = row P p a z := by simp only [row, mark_mod]

lemma row_sum (P : ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℂ) :
    ∑ z ∈ range p, row P p a z = 0 := by
  unfold row
  rw [← sum_div, sum_comm]
  suffices h : ∀ v : ℕ, (∑ z ∈ range p, ((mark p (z + v) : ℂ) - 1) * a v) = 0 by
    simp only [h, sum_const_zero, zero_div]
  intro v
  rw [← sum_mul, sum_sub_distrib, ← Complex.ofReal_sum, sum_mark hp]
  simp

lemma norm_row_le {P p : ℕ} (hP : 0 < P) (hl : P ≤ p) (hu : p ≤ 2 * P)
    {a : ℕ → ℂ} (ha : ∀ v ∈ range P, ‖a v‖ ≤ 1) (z : ℕ) :
    ‖row P p a z‖ ≤ 3 := by
  have hp : 0 < p := hP.trans_le hl
  have hpos : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [row, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  have hh : (∑ v ∈ range P, mark p (z + v)) ≤ (p : ℝ) := by
    rw [← sum_mark_comm hp z]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => mark_nonneg _ _
  calc
    _ ≤ ∑ v ∈ range P, ‖((mark p (z + v) : ℂ) - 1) * a v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ v ∈ range P, (mark p (z + v) + 1) := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (ha v hv))
      apply le_trans (norm_sub_le _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mark_nonneg _ _), norm_one]
    _ ≤ _ := by
      have hu' : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hu
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith

variable {D : Type*} [Fintype D] [Nonempty D] {S : Finset ℕ} {P : ℕ}

/-- A deterministic dictionary, with rows indexed by primes and columns by positions. -/
def Bounded (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : Prop :=
  ∀ d p, p ∈ S → ∀ v ∈ range P, ‖A d p v‖ ≤ 1

/-- The difference of the two normalized pairings. -/
def discrepancy (P : ℕ) (S : Finset ℕ) (A : ℕ → ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ p ∈ S, row P p (A p) z) / (S.card : ℂ)

/-- The largest absolute discrepancy after `z` has been revealed. -/
def worst (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) (z : ℕ) : ℝ :=
  maximum fun d => discrepancy P S (A d) z

lemma norm_discrepancy_le (A : D → ℕ → ℕ → ℂ) (d : D) (z : ℕ) :
    ‖discrepancy P S (A d) z‖ ≤ worst P S A z :=
  norm_le_maximum (fun i => discrepancy P S (A i) z) d

lemma worst_nonneg (A : D → ℕ → ℕ → ℂ) (z : ℕ) :
    0 ≤ worst P S A z := maximum_nonneg _

/-- The exact complete-period form of the prime deletion bound. -/
theorem period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), worst P S A z) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  max_bound hp hs ht ht' (fun d p => row P p (A d p))
    (fun d p _ z => row_mod P p (A d p) z)
    (fun d p h => row_sum P (hp p h).pos (A d p))
    (fun d p h => norm_row_le hP (hb p h).1 (hb p h).2 (hA d p h))

lemma discrepancy_eq_sub (A : ℕ → ℕ → ℂ) (z : ℕ) :
    discrepancy P S A z =
      (∑ p ∈ S, (∑ v ∈ range P, (mark p (z + v) : ℂ) * A p v) / (P : ℂ)) /
        (S.card : ℂ) -
      (∑ p ∈ S, (∑ v ∈ range P, A p v) / (P : ℂ)) / (S.card : ℂ) := by
  simp only [discrepancy, row, sub_mul, one_mul, sum_sub_distrib, sub_div]

lemma discrepancy_periodic (A : ℕ → ℕ → ℂ) :
    Function.Periodic (discrepancy P S A) (modulus S) := by
  intro z
  unfold discrepancy
  refine congrArg (fun w : ℂ => w / (S.card : ℂ)) (sum_congr rfl fun p hp => ?_)
  rw [← row_mod P p (A p) (z + modulus S), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_modulus hp), Nat.add_zero, Nat.mod_mod, row_mod]

lemma worst_periodic (A : D → ℕ → ℕ → ℂ) :
    Function.Periodic (worst P S A) (modulus S) := by
  intro z
  exact congrArg maximum (funext fun d => discrepancy_periodic (P := P) (S := S) (A d) z)

/-- Exact bound for a test selected separately at each residue. -/
theorem adaptive_period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), ‖discrepancy P S (A (which z)) z‖) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => norm_discrepancy_le A (which z) z))
    (Nat.cast_nonneg _)).trans (period_bound hP hp hs hb hA ht ht')

end Chowla.Erase
