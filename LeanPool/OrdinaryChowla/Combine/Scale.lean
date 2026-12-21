/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Family
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit scale comparisons for combining rows

The elementary lower bound for primes in a dyadic interval suffices. The
factorial modulus already used for the prefix prediction also controls
the squared covariance error. No further fitting precision is needed.
-/

@[expose] public section
noncomputable section

/-! ## Choosing one suffix and reducing to the prefix estimates

The choice can change the prime scale, the lengths, and the record
alphabets. The prefix average is taken before making this choice.
-/

section

open Finset
namespace Chowla.Combine
open Law

/-- Data at a candidate suffix, with a declared bound on the weighted
row fitting error. The prefix family includes all prefix choices. -/
def Candidate (u : Cut) (ε : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
  ∃ (β : Type) (ι : β → Type) (_ : Fintype β) (_ : ∀ b, Fintype (ι b))
    (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type) (_ : ∀ b, Fintype (σ b))
    (R : Records A B σ) (F : ℕ) (Q t : ℝ) (Y : Obs),
    R.Inputs u ε K F Q t Y ∧ R.meanBefore u Y ≤ e

/-- One common suffix giving enough accuracy for all prefixes together. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, Candidate u ε N (ε ^ 2 / 8192)

variable {u : Cut} {ε : ℝ} {N : ℕ}

theorem Candidate.select {δ : Type*} [Fintype δ] (w e : δ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1)
    (h : ∀ d, Candidate u ε N (e d)) (havg : ∑ d, w d * e d ≤ ε ^ 2 / 8192) :
    Candidate u ε N (ε ^ 2 / 8192) := by
  have hne : (univ : Finset δ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨d, _, hd⟩ := exists_min_image univ e hne
  have hmin : e d ≤ ε ^ 2 / 8192 := by
    calc
      _ = ∑ i, w i * e d := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hw i)).trans havg
  obtain ⟨P, K, hP, hK, β, ι, hβ, hι, A, B, σ, hσ, R, F, Q, t, Y, hi, he⟩ := h d
  exact ⟨P, K, hP, hK, β, ι, hβ, hι, A, B, σ, hσ, R, F, Q, t, Y, hi, he.trans hmin⟩

/-- The input with one weighted mean over suffixes suffices. -/
theorem supply_of_mean (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (δ : Type) (_ : Fintype δ) (w e : δ → ℝ),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
      (∀ d, Candidate u ε N (e d)) ∧ ∑ d, w d * e d ≤ ε ^ 2 / 8192) : Supply u := by
  intro ε hε N
  obtain ⟨δ, hδ, w, e, hw, h1, hd, havg⟩ := h ε hε N
  exact Candidate.select w e hw h1 hd havg

theorem prefix_supply (h : Supply u) : Prefix.Supply u := by
  intro ε hε N
  obtain ⟨P, K, hP, hK, β, ι, hβ, hι, A, B, σ, hσ, R, F, Q, t, Y, hi, he⟩ := h ε hε N
  have ready : R.Ready u ε K F Q t Y := ⟨hi, he⟩
  obtain ⟨C, D, est⟩ := ready.estimates hε
  exact ⟨P, K, hP, hK, β, ι, hβ, hι, A, F, t, Y, C, D, est⟩

/-- The prime-row estimates yield a common small sliding dictionary. -/
theorem recovery (h : Supply u) : Law.Recovery u :=
  Prefix.recovery (prefix_supply h)

end Chowla.Combine

end

open Finset
namespace Chowla.Combine
open Law

/-- Scale and error inequalities needed to combine prime tests. -/
structure Costs (P K : ℕ) (B Q ε : ℝ) : Prop where
  length : 200 ≤ K
  large : K ^ 6 ≤ P
  log : Real.log P ≤ K
  threshold : 2 ≤ Q
  scale : Q ^ 2 ≤ K
  lower : 1 ≤ B
  cap : 4 * B ≤ Q
  saving : 20000000 * B ^ 2 * Real.log P ≤ ε ^ 2 * Q

namespace Costs

variable {P K : ℕ} {B Q ε t : ℝ} (h : Costs P K B Q ε)
include h

theorem large_band : 200 ^ 4 ≤ P :=
  calc
    200 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left h.length _
    _ ≤ K ^ 6 := Nat.pow_le_pow_right (by have := h.length; omega) (by decide)
    _ ≤ _ := h.large

theorem band_pos : 0 < P := lt_of_lt_of_le (by decide) h.large_band

theorem one_le_log : 1 ≤ Real.log P := by
  have h₄ : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact h₄.trans (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 4 ≤ P from le_trans (by decide) h.large_band)))

theorem count : (P : ℝ) ≤ 8 * K * (primes P).card :=
  (Sieve.prime_count h.large_band).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.log (by norm_num))
      (Nat.cast_nonneg _))

theorem band_card : 4 * (K : ℝ) ^ 4 ≤ (primes P).card := by
  have hk : (200 : ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ h.count
  refine le_trans ?_ (show (K : ℝ) ^ 6 ≤ P by exact_mod_cast h.large)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K : ℝ) by linarith)
    (show 0 ≤ (K : ℝ) ^ 5 by positivity)]

theorem records {L : ℕ} (hL : (K : ℝ) ^ 5 * Real.log L ≤ P) :
    4 * (K : ℝ) ^ 3 * Real.log L ≤ (primes P).card := by
  have hk : (200 : ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  have hlog : 0 ≤ Real.log L := by
    by_cases hl : L = 0
    · simp [hl]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hl)
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ (hL.trans h.count)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K : ℝ) by linarith)
    (show 0 ≤ (K : ℝ) ^ 4 * Real.log L by positivity)]

theorem exposure_error : charge P B Q ≤ ε ^ 2 / 8192 := by
  have hQ : 0 < Q := by linarith only [h.threshold]
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (by have := h.length; omega)
  have hm : (0 : ℝ) < (primes P).card := lt_of_lt_of_le (by positivity) h.band_card
  have hcnt := (div_le_iff₀ hm).mpr (Sieve.prime_count h.large_band)
  have hlog := h.one_le_log
  have hB : 1 ≤ B ^ 2 := one_le_pow₀ h.lower
  have hprod := one_le_mul_of_one_le_of_one_le hB hlog
  unfold charge
  rw [div_le_iff₀ hQ]
  linarith only [h.saving, hprod, mul_le_mul_of_nonneg_left hlog (sq_nonneg B),
    mul_le_mul_of_nonneg_left hcnt (sq_nonneg B)]

theorem fit_error (ht : 0 ≤ t) (hprec : ((3 * K).factorial : ℝ) * t ≤ ε) :
    B * t ^ 2 ≤ ε ^ 2 / 8192 := by
  have hk : (200 : ℝ) ≤ K := by exact_mod_cast h.length
  have hB : B ≤ (K : ℝ) := by nlinarith only [h.cap, h.threshold, h.scale]
  have hfac : (K : ℝ) ^ 2 ≤ (3 * K).factorial := by
    have hn : K ^ 2 ≤ (3 * K).factorial := by
      refine le_trans ?_ (Nat.factorial_le (show K + 1 ≤ 3 * K by have := h.length; omega))
      rw [Nat.factorial_succ, sq]
      exact Nat.mul_le_mul (Nat.le_succ K) (Nat.self_le_factorial K)
    exact_mod_cast hn
  have hcube : 8192 ≤ (K : ℝ) ^ 3 :=
    (show (8192 : ℝ) ≤ 200 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk 3)
  have hd : 8192 * B ≤ ((3 * K).factorial : ℝ) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hfac 2)
    linarith only [hB, mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hx := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hprec 2
  rw [mul_pow] at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

end Costs

end Chowla.Combine
