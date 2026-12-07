/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import LeanPool.LargePrimeGaps.Section2.Elementary

/-!
# Proposition 2.3: the mass inequality

`mass_inequality`: let `2 ≤ l < m`, `Y ≥ l` real and `J` an integer, and let `Nbar_κ ≥ N_κ^{≤
Y}` for
`J < κ < K = log m / log l`. If
`J (θ(Y) - θ(l)) + log Y Σ_{J < κ < K} Nbar_κ < log C(m, l) - π(l) log m`, then `P(B) > Y`.

Lemma 2.1(b) (`Σ_{p ≤ l} v_p log p ≤ π(l) log m`) and the bookkeeping
`v_p(C(m, l)) ≤ J + #{J < κ < K : p ∈ P_κ}` of Lemma 2.1(a) are part of the proof. The paper's
hypothesis `J ≥ 1` is not needed.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Chebyshev

/-- A prime above `Y` dividing `C(m, l)` gives `P(B) > Y`. -/
theorem lt_blockLargestPrime_of_dvd_choose {m l p : ℕ} {Y : ℝ} (hlm : l ≤ m) (hp : p.Prime)
    (hpd : p ∣ m.choose l) (hY : Y < p) : Y < blockLargestPrime m l := by
  have hprod : ∏ b ∈ Ioc (m - l) m, b = l.factorial * m.choose l := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    rw [show Ioc (m - l) m = (range l).image (fun i => m - i) by
      ext b
      simp only [mem_Ioc, mem_image, mem_range]
      constructor
      · intro h; exact ⟨m - b, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega]
    rw [prod_image fun a ha b hb h => by
      simp only [coe_range, Set.mem_Iio] at ha hb
      omega]
  have hne : ∏ b ∈ Ioc (m - l) m, b ≠ 0 := by
    rw [hprod]
    exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.choose_pos hlm).ne'
  have hmem : p ∈ (∏ b ∈ Ioc (m - l) m, b).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, by rw [hprod]; exact Dvd.dvd.mul_left hpd _, hne⟩
  have : p ≤ blockLargestPrime m l := le_sup (f := id) hmem
  exact hY.trans_le (by exact_mod_cast this)

/-- **Proposition 2.3** (mass inequality). Here `K = log m / log l` and
`∑_{J < κ < K}` runs over `κ ∈ (J, ⌈K⌉)`; the paper's `J ≥ 1` is not needed. -/
theorem mass_inequality {m l J : ℕ} {Y : ℝ} (hl : 2 ≤ l) (hlm : l < m) (hY : (l : ℝ) ≤ Y)
    (Nbar : ℕ → ℝ)
    (hN : ∀ κ : ℕ, J < κ → (κ : ℝ) < log m / log l → (powDvdBlockCount m l κ Y : ℝ) ≤ Nbar κ)
    (h : J * (θ Y - θ l) + log Y * ∑ κ ∈ Ioo J ⌈log m / log l⌉₊, Nbar κ <
      log (m.choose l) - Nat.primeCounting l * log m) :
    Y < blockLargestPrime m l := by
  by_contra hcon
  have hle : ∀ p, p.Prime → p ∣ m.choose l → (p : ℝ) ≤ Y := fun p hp hd => by
    by_contra h'
    exact hcon (lt_blockLargestPrime_of_dvd_choose hlm.le hp hd (not_le.1 h'))
  set C := m.choose l with hCdef
  have hC : 0 < C := Nat.choose_pos hlm.le
  have hm0 : 0 < m := by omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlogl : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
  have hY0 : 0 < Y := hlR.trans_le hY
  have hlogY : 0 ≤ log Y := log_nonneg (by linarith [show (2 : ℝ) ≤ l by exact_mod_cast hl])
  set I := Ioo J ⌈log m / log l⌉₊
  set pf := C.primeFactors
  -- `log C = Σ v_p log p`
  have hlogC : log (C : ℝ) = ∑ p ∈ pf, (C.factorization p : ℝ) * log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hC.ne']
    rw [Nat.cast_prod, log_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, log_pow]
  rw [← sum_filter_add_sum_filter_not pf (fun p => p ≤ l)] at hlogC
  -- small primes (Lemma 2.1(b))
  have hsmall : ∑ p ∈ pf.filter (· ≤ l), (C.factorization p : ℝ) * log p ≤
      Nat.primeCounting l * log m := by
    have hcard : (pf.filter (· ≤ l)).card ≤ Nat.primeCounting l := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      refine card_le_card fun p hp => ?_
      rw [mem_filter, Nat.mem_primeFactors] at hp
      rw [Nat.primesLE_eq_filter_range, mem_filter, mem_range]
      exact ⟨by omega, hp.1.1⟩
    calc ∑ p ∈ pf.filter (· ≤ l), (C.factorization p : ℝ) * log p
        ≤ ∑ p ∈ pf.filter (· ≤ l), log (m : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
          rw [← log_pow]
          refine log_le_log (by have := hpp.pos; positivity) ?_
          exact_mod_cast Nat.pow_factorization_choose_le hm0
      _ = (pf.filter (· ≤ l)).card * log (m : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Nat.primeCounting l * log m := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
          exact log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  -- large primes: `v_p ≤ J + #{κ ∈ (J, K) : p ∈ P_κ}`
  have hvp : ∀ p ∈ pf.filter (fun p => ¬ p ≤ l),
      C.factorization p ≤ J + (I.filter fun κ => PowDvdBlock m l κ p).card := by
    intro p hp
    rw [mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    have hlp : l < p := by omega
    have hsub : Ioc J (C.factorization p) ⊆ I.filter fun κ => PowDvdBlock m l κ p := by
      intro κ hκ
      rw [mem_Ioc] at hκ
      have hdvd : p ^ κ ∣ C := (hpp.pow_dvd_iff_le_factorization hC.ne').2 hκ.2
      have hκm : p ^ κ ≤ m :=
        (Nat.pow_le_pow_right hpp.pos hκ.2).trans (Nat.pow_factorization_choose_le hm0)
      rw [mem_filter, mem_Ioo]
      refine ⟨⟨hκ.1, ?_⟩, hpp, hlp, ?_⟩
      · rw [Nat.lt_ceil, lt_div_iff₀ hlogl]
        have h1 : (κ : ℝ) * log p ≤ log m := by
          rw [← log_pow]
          exact log_le_log (by have := hpp.pos; positivity) (by exact_mod_cast hκm)
        have h2 : log (l : ℝ) < log p := log_lt_log hlR (by exact_mod_cast hlp)
        have h3 : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
        nlinarith
      · obtain ⟨i, hi, hdi⟩ := (prime_pow_dvd_choose_iff hpp hlp hlm.le (by omega)).1 hdvd
        exact ⟨m - i, mem_Ioc.2 ⟨by omega, by omega⟩, hdi⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    omega
  have hlarge : ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), (C.factorization p : ℝ) * log p ≤
      J * (θ Y - θ l) + log Y * ∑ κ ∈ I, Nbar κ := by
    have hpY : ∀ p ∈ pf.filter (fun p => ¬ p ≤ l), (p : ℝ) ≤ Y := fun p hp => by
      rw [mem_filter, Nat.mem_primeFactors] at hp
      exact hle p hp.1.1 hp.1.2.1
    have step1 : ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), (C.factorization p : ℝ) * log p ≤
        ∑ p ∈ pf.filter (fun p => ¬ p ≤ l),
          (J * log p + log Y * ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
      have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hlogpY : log (p : ℝ) ≤ log Y := log_le_log (by exact_mod_cast hpp.pos) (hpY p hp)
      have hv : (C.factorization p : ℝ) ≤ J +
          ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ) := by
        exact_mod_cast hvp p hp
      have hc0 : (0 : ℝ) ≤ ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have step2 : ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), (J : ℝ) * log p ≤ J * (θ Y - θ l) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hlY : l ≤ ⌊Y⌋₊ := Nat.le_floor hY
      have hsub : Nat.primesLE l ⊆ Nat.primesLE ⌊Y⌋₊ := by
        intro p hp
        rw [Nat.primesLE_eq_filter_range, mem_filter, mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE_log, ← sum_sdiff hsub, add_sub_cancel_right]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
      · intro p hp
        have hpY := hpY p hp
        rw [mem_filter, Nat.mem_primeFactors] at hp
        rw [mem_sdiff, Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, mem_filter,
          mem_filter, mem_range, mem_range]
        exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hpY), hp.1.1⟩, fun h => hp.2 (by omega)⟩
      · exact log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.1 hp).1).one_lt.le)
    have step3 : ∑ p ∈ pf.filter (fun p => ¬ p ≤ l),
        ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ) ≤
        ∑ κ ∈ I, Nbar κ := by
      calc ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ)
          = ∑ κ ∈ I, (((pf.filter fun p => ¬ p ≤ l).filter (PowDvdBlock m l κ)).card : ℝ) := by
            simp only [natCast_card_filter]
            exact sum_comm
        _ ≤ ∑ κ ∈ I, (powDvdBlockCount m l κ Y : ℝ) := by
            refine sum_le_sum fun κ _ => ?_
            unfold powDvdBlockCount
            refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
            rw [mem_filter] at hp ⊢
            exact ⟨mem_Iic.2 (Nat.le_floor (hpY p hp.1)), hp.2⟩
        _ ≤ ∑ κ ∈ I, Nbar κ := by
            refine sum_le_sum fun κ hκ => ?_
            rw [mem_Ioo, Nat.lt_ceil] at hκ
            exact hN κ hκ.1 hκ.2
    calc ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), (C.factorization p : ℝ) * log p
        ≤ _ := step1
      _ = ∑ p ∈ pf.filter (fun p => ¬ p ≤ l), (J : ℝ) * log p +
            log Y * ∑ p ∈ pf.filter (fun p => ¬ p ≤ l),
              ((I.filter fun κ => PowDvdBlock m l κ p).card : ℝ) := by rw [sum_add_distrib, mul_sum]
      _ ≤ J * (θ Y - θ l) + log Y * ∑ κ ∈ I, Nbar κ :=
          add_le_add step2 (mul_le_mul_of_nonneg_left step3 hlogY)
  linarith

end LargePrimeGaps
