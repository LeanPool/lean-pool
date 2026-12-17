/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Polynomial
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interval distribution of the polynomial majorant

Each interval can lose an additive P/U. In particular, any subset
carrying at least P/D mass has diameter at least P/(4D) provided
P and U both exceed 4D. -/

@[expose] public section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- Nonnegative weight with small discrepancy against polynomial phases on every subinterval. -/
structure Accurate (j P U : ℕ) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ W n
  estimate : ∀ a b : ℕ, b ≤ 2 * P → ∀ F : Polynomial ℝ, F.natDegree ≤ j →
    U * ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((W n : ℂ) - 1)‖ ≤ (P : ℝ)

variable {j P U R D T : ℕ} {W : ℕ → ℝ}

theorem accurate_sieve [NeZero (4 * P)] (he : ∀ a b, 4 * U *
      gowersNorm (j + 1) (fluctuation (j + 1) R P a b (N := 4 * P)) ≤ 1) :
    Accurate j P U (weight (j + 1) R P) := by
  refine ⟨weight_nonneg _ _ _, fun a b hb F hf => ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (polynomial_discrepancy (a := a) (N := 4 * P) (R := R) (P := P) (by omega : 2 * b ≤ 4 * P) F hf)
      (Nat.cast_nonneg U)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (he a b) (Nat.cast_nonneg (α := ℝ) P)]

theorem Accurate.interval (h : Accurate j P U W) (a b : ℕ) (hb : b ≤ 2 * P) :
    U * (∑ n ∈ Ico a b, W n) ≤ U * ((b - a : ℕ) : ℝ) + P := by
  have h0 := h.estimate a b hb 0 (by simp)
  simp only [eval_zero, ePhase_zero, one_mul, sum_sub_distrib, ← Complex.ofReal_sum,
    sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h0
  have hh := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg U)).trans h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hh
  linarith only [hh]

theorem Accurate.prefix (h : Accurate j P U W) (hU : 0 < U) :
    ∑ n ∈ range (2 * P), W n ≤ 3 * P := by
  have ht := h.interval 0 (2 * P) le_rfl
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at ht
  push_cast at ht
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hU : (0 : ℝ) < U)).mp
  linarith only [ht, mul_le_mul_of_nonneg_right hU' (Nat.cast_nonneg (α := ℝ) P)]

theorem sieve_mass (hR : 0 < R) (hp : threshold j R ≤ P)
    (hcount : (P : ℝ) ≤ 8 * Real.log P * (primes P).card)
    (hcost : 8 * T * loss j R ≤ (D : ℝ))
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (primes P).card ≤ T * S.card) :
    (P : ℝ) ≤ D * ∑ n ∈ S, weight j R P n := by
  have hp' := (threshold_gt j hR).le.trans hp
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hp')
  have hmass : ∑ _n ∈ S, Real.log P ≤ loss j R * ∑ n ∈ S, weight j R P n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨⟨hl, _⟩, hn'⟩ := mem_primes.mp (hs hn)
    exact prime_le_weight hR hp hn' hl
  calc
    _ ≤ 8 * Real.log P * (primes P).card := hcount
    _ ≤ 8 * Real.log P * ((T : ℝ) * S.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    _ = (8 * T : ℝ) * ∑ _n ∈ S, Real.log P := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (8 * T : ℝ) * (loss j R * ∑ n ∈ S, weight j R P n) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (sum_nonneg fun _ _ => weight_nonneg _ _ _ _)

theorem Accurate.separated (h : Accurate j P U W) (hp : 0 < P) (hU : 4 * D ≤ U)
    (hP : 4 * D ≤ P) (S : Finset ℕ) (hs : S ⊆ range (2 * P))
    (hm : (P : ℝ) ≤ D * ∑ n ∈ S, W n) :
    ∃ p ∈ S, ∃ q ∈ S, p ≤ q ∧ P ≤ 4 * D * (q - p) := by
  have hp' := (Nat.cast_pos.mpr hp : (0 : ℝ) < P)
  have hd : 0 < D := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul] at hm
    exact hp'.not_ge hm
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at hm
    exact hp'.not_ge hm
  let p := S.min' hne
  let q := S.max' hne
  have hq : q ∈ S := max'_mem _ _
  have hpS : p ∈ S := min'_mem _ _
  have hpq : p ≤ q := min'_le S _ hq
  refine ⟨p, hpS, q, hq, hpq, ?_⟩
  have htop : q + 1 ≤ 2 * P := mem_range.mp (hs hq)
  have hsub : S ⊆ Ico p (q + 1) :=
    fun n hn => mem_Ico.mpr ⟨min'_le _ _ hn, Nat.lt_succ_of_le (le_max' _ _ hn)⟩
  have hl := hm.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h.nonneg n)) (Nat.cast_nonneg _))
  have hu := h.interval p (q + 1) htop
  rw [show q + 1 - p = (q - p) + 1 by omega, Nat.cast_add, Nat.cast_one] at hu
  have hU' : 4 * (D : ℝ) ≤ U := by exact_mod_cast hU
  have hP' : 4 * (D : ℝ) ≤ P := by exact_mod_cast hP
  have hpos : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hh : (P : ℝ) ≤ 4 * D * ((q - p : ℕ) : ℝ) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hl hpos.le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_right hU' hp'.le,
      mul_le_mul_of_nonneg_right hP' hpos.le,
      show 0 ≤ (P : ℝ) * U by positivity]
  exact_mod_cast hh

end Chowla.Sieve
