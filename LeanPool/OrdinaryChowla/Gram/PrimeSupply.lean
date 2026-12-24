/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Choice
public import LeanPool.OrdinaryChowla.Ladder.Theta
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Counts for the auxiliary prime bands

Omit primes dividing the actual upper block length. Their total log
mass costs at most the logarithm of that length.
-/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {x M : ℕ} {ξ : ℝ}

/-- The upper count suffices without a narrow-interval error term. -/
lemma dyadic_upper (hx : 0 < x) : ((primes x).card : ℝ) * log x ≤ 4 * x := by
  let S := Nat.primesLE (2 * x)
  have hsub : primes x ⊆ S := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_primes.mp h).1.2.le, (mem_primes.mp h).2⟩
  have ht : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  calc
    _ = ∑ _p ∈ primes x, log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ primes x, log p := sum_le_sum fun p h =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_primes.mp h).1.1)
    _ ≤ ∑ p ∈ S, log p := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta (↑(2 * x) : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ log 4 * (↑(2 * x) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4 * x := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) x)]

/-- A dyadic lower bound from the same theta input as the narrow count. -/
lemma dyadic_lower (hθ : Theta) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) ≤ 8 * log x * (primes x).card := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4] with x hN' hx hl
  change 4 ≤ log (x : ℝ) at hl
  have hpos : 0 < (x : ℝ) := by linarith
  let y := 3 * (x : ℝ) / 2
  have hxy : (x : ℝ) ≤ y := by unfold y; linarith
  have hy : y < 2 * x := by unfold y; linarith
  have hclose {z : ℝ} (hz : (x : ℝ) ≤ z) : |Chebyshev.theta z - z| ≤ z / 16 := by
    have hh := hl.trans (Real.log_le_log hpos hz)
    exact (hN z (hN'.trans hz)).trans (div_le_div_of_nonneg_left
      (hpos.le.trans hz) (by norm_num) (by nlinarith))
  have hmass : (x : ℝ) / 4 ≤ Chebyshev.theta y - Chebyshev.theta x := by
    have h₁ := (abs_le.mp (hclose le_rfl)).2
    have h₂ := (abs_le.mp (hclose hxy)).1
    unfold y at *
    linarith
  let S := Nat.primesLE x
  let T := Nat.primesLE ⌊y⌋₊
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_floor hxy), hp⟩
  have hd : T \ S ⊆ primes x := by
    intro p h
    obtain ⟨ht, hs⟩ := mem_sdiff.mp h
    obtain ⟨hpy, hp⟩ := Nat.mem_primesLE.mp ht
    have hlt : x < p := lt_of_not_ge (fun hh => hs (Nat.mem_primesLE.mpr ⟨hh, hp⟩))
    have hu : (p : ℝ) < 2 * x := ((Nat.le_floor_iff (hpos.le.trans hxy)).mp hpy).trans_lt hy
    exact mem_primes.mpr ⟨⟨hlt.le, by exact_mod_cast hu⟩, hp⟩
  have hu : Chebyshev.theta y - Chebyshev.theta x ≤
      (primes x).card * (2 * log x) := by
    rw [Chebyshev.theta_eq_sum_primesLE y, Chebyshev.theta_eq_sum_primesLE_log x,
      ← sum_sdiff_eq_sub hsub]
    refine (sum_le_sum_of_subset_of_nonneg hd (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (old_prime x p hp).one_le))).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h₁ := (old_prime x p hp).pos
    have h₂ : (p : ℝ) < 2 * x := by exact_mod_cast (mem_primes.mp hp).1.2
    have h₃ := Real.log_le_log (by positivity : 0 < (p : ℝ))
      (show (p : ℝ) ≤ (x : ℝ) ^ 2 by nlinarith)
    simpa using h₃
  linarith only [hu, hmass]

/-- Open narrow interval, before excluding prime divisors of M. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (primes x).filter (fun p => x < p ∧ (p : ℝ) < x * (2 : ℝ) ^ ξ)

/-- The selected band omits all divisors of the upper block length. -/
def band (x M : ℕ) (ξ : ℝ) : Finset ℕ := strip x ξ \ M.primeFactors

lemma strip_subset (x : ℕ) (ξ : ℝ) : strip x ξ ⊆ primes x :=
  filter_subset _ _

lemma band_subset (x M : ℕ) (ξ : ℝ) : band x M ξ ⊆ primes x :=
  sdiff_subset.trans (strip_subset x ξ)

lemma band_range (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    x < p ∧ (p : ℝ) < x * (2 : ℝ) ^ ξ :=
  by
    have h := (mem_sdiff.mp hp).1
    rw [strip, mem_filter] at h
    exact h.2

lemma band_prime (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) : p.Prime :=
  old_prime x p (band_subset x M ξ hp)

lemma band_coprime (hM : 0 < M) (x : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    p.Coprime M := by
  have hh := band_prime x M ξ p hp
  exact hh.coprime_iff_not_dvd.mpr (fun hd => (mem_sdiff.mp hp).2
    (Nat.mem_primeFactors.mpr ⟨hh, hd, hM.ne'⟩))

lemma eventually_strip (hθ : Theta) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) * ξ ≤ 32 * (strip x ξ).card * log x := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (100 / ξ)
  filter_upwards [hn.eventually hθ.count, hh] with x hc hlog
  change 100 / ξ ≤ log (x : ℝ) at hlog
  have hl : 1 ≤ log (x : ℝ) := le_trans ((le_div_iff₀ hξ).mpr (by linarith)) hlog
  apply hc ξ _ ((div_le_iff₀ (by positivity : 0 < log (x : ℝ) ^ 2)).mpr ?_) hξ'
  · intro p hp h₁ h₂
    have hu : (p : ℝ) < 2 * x := h₂.trans_le (by
      rw [mul_comm (2 : ℝ) (x : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ')
    have hlt : x < p := by exact_mod_cast h₁
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨⟨hlt.le, by exact_mod_cast hu⟩, hp⟩, hlt, h₂⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hξ).mp (hlog.trans (le_self_pow₀ hl (by decide)))

lemma removed_log (hx : 0 < x) (hM : 0 < M) (ξ : ℝ) :
    ((strip x ξ ∩ M.primeFactors).card : ℝ) * log x ≤ log M := by
  let S := strip x ξ ∩ M.primeFactors
  have hsub : S ⊆ M.primeFactors := inter_subset_right
  have prodpos : 0 < ∏ p ∈ M.primeFactors, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ = ∑ _p ∈ S, log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr
        (mem_primes.mp (strip_subset x ξ (mem_inter.mp hp).1)).1.1)
    _ ≤ ∑ p ∈ M.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = log (∏ p ∈ M.primeFactors, (p : ℝ)) := by
      rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors
        hp).ne_zero)]
    _ ≤ log M := Real.log_le_log prodpos (by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)))

lemma band_count (hx : 0 < x) (hM : 0 < M)
    (hc : (x : ℝ) * ξ ≤ 32 * (strip x ξ).card * log x) (hcost : 64 * log M ≤ x * ξ) :
    (x : ℝ) * ξ ≤ 64 * (band x M ξ).card * log x := by
  have hcard : ((band x M ξ).card : ℝ) + (strip x ξ ∩ M.primeFactors).card =
      (strip x ξ).card := by exact_mod_cast card_sdiff_add_card_inter (strip x ξ) M.primeFactors
  linarith only [congrArg (fun t => t * log x) hcard, hc, hcost, removed_log hx hM ξ]

end Chowla.Gram
