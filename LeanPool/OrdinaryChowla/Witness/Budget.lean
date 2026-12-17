/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Prime
public import LeanPool.OrdinaryChowla.Witness.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dyadic budget for concatenation

A lower bound of 2^(-u) on the mean row energy yields a full-interval
norm at least 2^(-A (u+1)), as soon as the prime scale and the ratio
N/P² are sufficiently large. Here A depends only on the order.
-/

@[expose] public section
noncomputable section

/-! ## From prime progression energies to full-interval Gowers norms -/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M : ℕ} {f : ℤ → ℂ} {ε : ℝ}

/-- The gain after averaging over the whole dyadic prime band. -/
def joinedGain (s : ℕ) (ε : ℝ) : ℝ := ε ^ joinPower s / (2 * joinLoss s)

/-- A sufficient error budget at a given prime scale, with no unknown
    prime-count constants. -/
def joinError (s N P : ℕ) : ℝ :=
  cost s * (32 * (P : ℝ) ^ 2 / N + 8 * Real.log P / P)

theorem joinedGain_pos (s : ℕ) (hε : 0 < ε) : 0 < joinedGain s ε := by
  have h := joinLoss_pos s
  unfold joinedGain
  positivity

theorem joinedGain_mono (s : ℕ) {δ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ δ) :
    joinedGain s ε ≤ joinedGain s δ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hε h _)
    (mul_nonneg (by norm_num) (joinLoss_pos _).le)

theorem band_card (hP : 200 ^ 4 ≤ P) :
    (1 : ℝ) / (primes P).card ≤ 8 * Real.log P / P := by
  have h₀ : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₁ : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (band_nonempty hP))
  rw [div_le_div_iff₀ h₁ h₀, one_mul]
  exact Sieve.prime_count hP

theorem prime_coprime (P : ℕ) (p : ℕ) (hp : p ∈ primes P) (q : ℕ) (hq : q ∈ primes P)
    (hn : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (mem_primes.mp hq).2).mpr hn

theorem window_gowers_le_one (hs : 0 < s) (N : ℕ) (hu : ∀ x, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm s (window N) f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * N ≤ 10 * N + 1 by omega)
  exact Direct.finiteSupportGowersNorm_le_one_of_embedding h.reflects j f (fun x _ => hu x)

theorem join_gain (s : ℕ) {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : ε ^ joinPower s ≤ joinLoss s * (u ^ (2 ^ joinOrder s) + e))
    (he : e ≤ joinedGain s ε) :
    joinedGain s ε ≤ u := by
  have hl := joinLoss_pos s
  have hm : u ^ (2 ^ joinOrder s) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu hu'
      (show 1 ≤ (2 : ℕ) ^ joinOrder s from Nat.succ_le_of_lt (by positivity))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hm he) hl.le)
  unfold joinedGain at *
  rw [div_le_iff₀ (by positivity : 0 < 2 * joinLoss s)]
  have h₂ : joinLoss s * (ε ^ joinPower s / (2 * joinLoss s)) =
      ε ^ joinPower s / 2 := by field_simp
  rw [mul_add, h₂] at h₁
  linarith

/-- One full dyadic prime band with arbitrary common padding. -/
theorem high_rows (hs : 0 < s) (hP : 200 ^ 4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s M (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have h := join_rows hs (by omega : 0 < P) hN (band_nonempty hP)
    (fun _ h => (mem_primes.mp h).1) (prime_coprime P) hf hu hM hMN hcover
  refine join_gain s (window_gowers_nonneg (joinOrder_pos hs) N f)
    (window_gowers_le_one (joinOrder_pos hs) N hu) ((pow_le_pow_left₀ hε hrow _).trans h) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (band_card hP)) (cost_nonneg _)) he

/-- Specialization to the least common row length covering all classes. -/
theorem high_padded (hs : 0 < s) (hP : 200 ^ 4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s (padded N P) (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have hp : 0 < P := by omega
  have heq : padded N P = rowLength N P 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hp (by omega : P ≤ N) (by omega : 0 < P)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  exact high_rows hs hP hN hf hu hM hMN hcover hε hrow he

end Chowla.Witness

end

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M b : ℕ} {f : ℤ → ℂ}

private theorem log_ratio (hP : 2 ^ (2 * b) ≤ P) :
    8 * Real.log P / P ≤ 16 * (2⁻¹ : ℝ) ^ b := by
  let x := (2 : ℝ) ^ b
  have hx : 0 < x := by unfold x; positivity
  have h : x ^ 2 ≤ (P : ℝ) := by
    rw [Nat.mul_comm, pow_mul] at hP
    unfold x
    exact_mod_cast hP
  have hp : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h
  have hx' : x ≤ (P : ℝ) / x := (le_div_iff₀ hx).mpr (by rwa [← pow_two])
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have hl' : Real.log P ≤ 2 * ((P : ℝ) / x) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  rw [inv_pow, ← div_eq_mul_inv]
  change 8 * Real.log P / P ≤ 16 / x
  rw [div_le_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 8))
    (le_of_eq (by ring))

private theorem square_ratio (hp : 0 < P) (hN : 2 ^ b * P ^ 2 ≤ N) :
    32 * (P : ℝ) ^ 2 / N ≤ 32 * (2⁻¹ : ℝ) ^ b := by
  have h : (2 : ℝ) ^ b * P ^ 2 ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 32))

theorem error_dyadic (s : ℕ) (hP : 2 ^ (2 * b) ≤ P) (hN : 2 ^ b * P ^ 2 ≤ N) :
    joinError s N P ≤ (48 * cost s) * (2⁻¹ : ℝ) ^ b := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (square_ratio hp hN) (log_ratio hP)) (cost_nonneg s)) ?_
  exact le_of_eq (by ring)

theorem gain_dyadic (s : ℕ) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ u : ℕ,
      (1 + 48 * cost s) * (2⁻¹ : ℝ) ^ (A * (u + 1)) ≤ joinedGain s ((2⁻¹ : ℝ) ^ u) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 + 48 * cost s) * (2 * joinLoss s))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + joinPower s + 34, by omega, ?_⟩
  intro u
  have h : k + u * joinPower s ≤ (k + joinPower s + 34) * (u + 1) := by nlinarith
  have hc := cost_nonneg s
  have hl := joinLoss_pos s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) h) (by positivity : 0 ≤ 1 + 48 * cost s)).trans ?_
  rw [joinedGain, le_div_iff₀ (by positivity), pow_add, inv_pow 2 k, pow_mul]
  calc
    _ = ((1 + 48 * cost s) * (2 * joinLoss s) / (2 : ℝ) ^ k) *
          (((2⁻¹ : ℝ) ^ u) ^ joinPower s) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk.le)

/-- Error absorption and the full Gowers norm, uniformly over the signal
    precision and all admissible lengths. -/
theorem join_dyadic (hs : 0 < s) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ {u N P M : ℕ} {f : ℤ → ℂ},
      2 ^ (2 * (A * (u + 1))) ≤ P → 2 ^ (A * (u + 1)) * P ^ 2 ≤ N →
      Supported N f → (∀ x, ‖f x‖ ≤ 1) → 0 < M → M ≤ N → N ≤ P * M →
      (2⁻¹ : ℝ) ^ u ≤ rows s M (primes P) f →
      (2⁻¹ : ℝ) ^ (A * (u + 1)) ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  obtain ⟨A, hA, h⟩ := gain_dyadic s
  refine ⟨A, hA, ?_⟩
  intro u N P M f hp hn hf hu hM hMN hcover hrow
  have hb : 34 ≤ A * (u + 1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200 ^ 4 ≤ P := (show 200 ^ 4 ≤ (2 : ℕ) ^ 34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ 2 * (A * (u + 1)))).trans hp)
  have hn' : 4 * P ≤ N := by
    have h₁ : 4 ≤ (2 : ℕ) ^ (A * (u + 1)) := (show 4 ≤ (2 : ℕ) ^ 2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul h₁ h₂).trans hn
  have hc := cost_nonneg s
  have hgain := h u
  rw [add_mul, one_mul] at hgain
  refine (le_trans (le_add_of_nonneg_right (by positivity)) hgain).trans
    (high_rows hs hp' hn' hf hu hM hMN hcover (by positivity) hrow ?_)
  exact (error_dyadic s hp hn).trans ((le_add_of_nonneg_left (by positivity)).trans hgain)

end Chowla.Witness
