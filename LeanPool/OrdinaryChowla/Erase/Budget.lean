/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Entropy budgets for prime deletion

The time threshold and the boundedly many concatenated words both fit
within the original tolerance when each word list has sufficiently small
logarithmic size compared with the number of primes.
-/

@[expose] public section
noncomputable section
open Filter Finset
namespace Chowla.Law

private lemma price_bound {m d : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < (m : ℝ))
    (h : Real.log (4 * (d : ℝ)) ≤ 2 * t ^ 2 * m) :
    Erase.price m d t ≤ 22 * t := by
  have hdiv := (div_le_iff₀ hm).mpr h
  calc
    _ ≤ 18 * t + 2 * (2 * t ^ 2) / t :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (by norm_num)) ht.le)
    _ = 22 * t := by field_simp; ring

private lemma eventually_cutoff_price {t : ℝ} (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, (P : ℝ) ≤ 8 * Real.log P * m →
      0 < (m : ℝ) ∧ Real.log (4 * ((2 * P + 2 : ℕ) : ℝ)) ≤ t ^ 2 * m := by
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < t ^ 2 / 16 by positivity)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hlog, hnat.eventually (eventually_ge_atTop (16 : ℝ))]
    with P hL hP
  intro m hm
  have hpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (P : ℝ) ^ 2‖ ≤ t ^ 2 / 16 * ‖(P : ℝ)‖ at hL
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hL
  have hh : 2 * Real.log (P : ℝ) ≤ t ^ 2 * m := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hL, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  constructor
  · by_contra! hn
    linarith only [hh, hpos, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]
  · have hs : 4 * ((2 * P + 2 : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hu := Real.log_le_log (by positivity) hs
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    exact hu.trans hh

/-- Simultaneous price control for one word and the full product of shifted words. -/
theorem eventually_prices (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η t : ℝ, 0 < η ∧ 0 < t ∧ t ≤ 1 / 3 ∧ ∀ᶠ P : ℕ in atTop,
      (P : ℝ) ≤ 8 * Real.log P * (primes P).card → ∀ d : ℕ, 0 < d →
      Real.log d ≤ η * (primes P).card →
        Erase.price (primes P).card d t ≤ ε ∧
        Erase.price (primes P).card ((2 * P + 2) * d ^ (2 * s.sup id + 1)) t ≤ ε := by
  let t := min (ε / 22) (1 / 3)
  let k := 2 * s.sup id + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have he : 22 * t ≤ ε := by linarith only [show t ≤ ε / 22 from min_le_left _ _]
  refine ⟨t ^ 2 / k, t, by positivity, ht, min_le_right _ _, ?_⟩
  filter_upwards [eventually_cutoff_price ht] with P hP
  intro hp d hd hsize
  obtain ⟨hm, hc⟩ := hP _ hp
  have hkd : (k : ℝ) * Real.log d ≤ t ^ 2 * (primes P).card := by
    refine (mul_le_mul_of_nonneg_left hsize hk'.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']
  have hu : Real.log (4 * (((2 * P + 2) * d ^ k : ℕ) : ℝ)) ≤
      2 * t ^ 2 * (primes P).card := by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith only [hc, hkd]
  have hsmall : d ≤ (2 * P + 2) * d ^ k := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ d by omega) (show 1 ≤ k by omega)
  have hl : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (((2 * P + 2) * d ^ k : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) (by norm_num))
  exact ⟨(price_bound ht hm (hl.trans hu)).trans he, (price_bound ht hm hu).trans he⟩

end Chowla.Law
