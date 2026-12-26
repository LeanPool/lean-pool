/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift

/-!
# Forced divisors of a Lonely Runner counterexample

Unconditional and `(H_K)`-assisted divisibility results for the product `∏ i, v i` of a
counterexample `v : Fin K → ℕ` to the Lonely Runner Conjecture:

1. `exists_dvd_of_counterexample`: for any `2 ≤ d ≤ K + 1`, some coordinate `v i` is divisible
   by `d` (otherwise `t = 1 / d` witnesses `HasLR v`).
2. `prime_pow_dvd_prod_of_counterexample` and `lcm_dvd_prod_of_counterexample`:
   `lcm(2..K+1) ∣ ∏ i, v i` unconditionally (no `HypH`, no `IsPrimitive`).
   For `K = 16` and `K = 17`, this gives `12252240 = 2^4 · 3^2 · 5 · 7 · 11 · 13 · 17 ∣ ∏ i, v i`.
3. `injective_of_counterexample`: under `HypH K`, a counterexample has pairwise distinct
   coordinates.
4. `sum_cost_ge_of_counterexample` and `card_not_dvd_ge_of_prime`: consequences of
   `weighted_shift` under `HypH K` and `IsPrimitive v` (for every prime `p` with `2p ≤ K + 1`,
   at least `p` coordinates are not divisible by `p`).
5. `D16_dvd_of_two_three` and `D17_dvd_of_two_three`: clean reduction of the full forced-divisor
   arrow `hD` (`882161280 ∣ ∏ i, v i` for `K = 16` and `1764322560 ∣ ∏ i, v i` for `K = 17`)
   purely to the 2-adic and 3-adic prime powers `2^7` (resp. `2^8`) and `3^4`.
-/

@[expose] public section

namespace LonelyRunner

/-! ## §1  Elementary divisor forcing -/

/-- If `d > 0` does not divide `a`, then `‖a / d‖ ≥ 1 / d`. -/
theorem dist1_div_ge_of_not_dvd {a d : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ a) :
    1 / (d : ℝ) ≤ dist1 ((a : ℝ) / (d : ℝ)) := by
  unfold dist1
  set z : ℤ := round ((a : ℝ) / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hne : (a : ℤ) - z * (d : ℤ) ≠ 0 := by
    intro h0
    have hzd : (a : ℤ) = z * (d : ℤ) := sub_eq_zero.mp h0
    have hdvdZ : (d : ℤ) ∣ (a : ℤ) := ⟨z, by linarith⟩
    exact hnd (Int.ofNat_dvd.mp hdvdZ)
  have habsZ : (1 : ℤ) ≤ |(a : ℤ) - z * (d : ℤ)| := Int.one_le_abs hne
  have habsR : (1 : ℝ) ≤ |((a : ℤ) - z * (d : ℤ) : ℝ)| := by exact_mod_cast habsZ
  have heq : (a : ℝ) / (d : ℝ) - (z : ℝ) = ((a : ℤ) - z * (d : ℤ) : ℝ) / (d : ℝ) := by
    push_cast
    field_simp [hd_ne]
  rw [heq, abs_div, abs_of_pos hd_pos]
  exact div_le_div_of_nonneg_right habsR hd_pos.le

/-- **Elementary divisor lemma.**  For any counterexample `v : Fin K → ℕ` and any integer
`2 ≤ d ≤ K + 1`, some coordinate `v i` is divisible by `d`. -/
theorem exists_dvd_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (hv : IsCounterexample v) {d : ℕ} (hd1 : 2 ≤ d) (hd2 : d ≤ K + 1) :
    ∃ i : Fin K, d ∣ v i := by
  by_contra h
  push Not at h
  apply hv.2
  refine ⟨1 / (d : ℝ), fun i => ?_⟩
  have hd_pos : 0 < d := by omega
  have h1 : 1 / ((K : ℝ) + 1) ≤ 1 / (d : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hd_pos)
    exact_mod_cast hd2
  have h2 : 1 / (d : ℝ) ≤ dist1 ((v i : ℝ) / (d : ℝ)) :=
    dist1_div_ge_of_not_dvd hd_pos (h i)
  have h3 : (1 / (d : ℝ)) * (v i : ℝ) = (v i : ℝ) / (d : ℝ) := by ring
  rw [h3]
  exact h1.trans h2

/-- Every `d` with `2 ≤ d ≤ K + 1` divides `∏ i, v i` for any counterexample `v`. -/
theorem dvd_prod_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (hv : IsCounterexample v) {d : ℕ} (hd1 : 2 ≤ d) (hd2 : d ≤ K + 1) :
    d ∣ ∏ i, v i := by
  obtain ⟨i, hi⟩ := exists_dvd_of_counterexample hv hd1 hd2
  exact dvd_trans hi (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

/-- Every prime power `p ^ a` with `2 ≤ p ^ a ≤ K + 1` divides `∏ i, v i`. -/
theorem prime_pow_dvd_prod_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (hv : IsCounterexample v) {p a : ℕ} (_hp : p.Prime)
    (h1 : 2 ≤ p ^ a) (h2 : p ^ a ≤ K + 1) :
    p ^ a ∣ ∏ i, v i :=
  dvd_prod_of_counterexample hv h1 h2

/-- **Full `lcm(2..K+1)` divisibility.**  Unconditionally (without `HypH` or `IsPrimitive`),
`lcm(2, 3, ..., K + 1) ∣ ∏ i, v i` for every counterexample `v : Fin K → ℕ`. -/
theorem lcm_dvd_prod_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (hv : IsCounterexample v) :
    (Finset.Icc 2 (K + 1)).lcm id ∣ ∏ i, v i :=
  Finset.lcm_dvd fun _ hd =>
    dvd_prod_of_counterexample hv (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

/-! ## §2  Unconditional forced divisors for `K = 16` and `K = 17` -/

theorem lcm_Icc_2_17 : (Finset.Icc 2 17).lcm id = 12252240 := by decide

theorem lcm_Icc_2_18 : (Finset.Icc 2 18).lcm id = 12252240 := by decide

/-- Unconditional forced divisor `12252240 = 2^4 · 3^2 · 5 · 7 · 11 · 13 · 17` for `K = 16`. -/
theorem forced_lcm_dvd_prod_16 {v : Fin 16 → ℕ} (hv : IsCounterexample v) :
    12252240 ∣ ∏ i, v i := by
  simpa [lcm_Icc_2_17] using lcm_dvd_prod_of_counterexample hv

/-- Unconditional forced divisor `12252240 = 2^4 · 3^2 · 5 · 7 · 11 · 13 · 17` for `K = 17`. -/
theorem forced_lcm_dvd_prod_17 {v : Fin 17 → ℕ} (hv : IsCounterexample v) :
    12252240 ∣ ∏ i, v i := by
  simpa [lcm_Icc_2_18] using lcm_dvd_prod_of_counterexample hv

/-- Unconditional odd prime factors `5 · 7 · 11 · 13 · 17 = 85085` for `K = 16`. -/
theorem odd_primes_dvd_prod_16 {v : Fin 16 → ℕ} (hv : IsCounterexample v) :
    85085 ∣ ∏ i, v i :=
  dvd_trans (by decide : 85085 ∣ 12252240) (forced_lcm_dvd_prod_16 hv)

/-- Unconditional odd prime factors `5 · 7 · 11 · 13 · 17 = 85085` for `K = 17`. -/
theorem odd_primes_dvd_prod_17 {v : Fin 17 → ℕ} (hv : IsCounterexample v) :
    85085 ∣ ∏ i, v i :=
  dvd_trans (by decide : 85085 ∣ 12252240) (forced_lcm_dvd_prod_17 hv)

/-! ## §3  Consequences of `HypH K` and `weighted_shift` -/

/-- Under `HypH K`, every counterexample `v : Fin K → ℕ` has pairwise distinct coordinates. -/
theorem injective_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (H : HypH K) (hv : IsCounterexample v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  apply hv.2
  set s : Finset ℕ := Finset.univ.image v
  have hsub : s ⊆ (Finset.univ.erase i).image v := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hki : k = i
    · subst hki
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩, hij.symm⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩
  have hcard : s.card < K := by
    calc s.card ≤ ((Finset.univ.erase i).image v).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase i).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin K)).card :=
          Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
      _ = K := by simp
  have hpos : ∀ a ∈ s, 0 < a := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact hv.1 k
  obtain ⟨t, ht⟩ := H s.card hcard s rfl hpos
  refine ⟨t, fun k => ?_⟩
  have h1 : 1 / ((K : ℝ) + 1) ≤ 1 / ((s.card : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hle : (s.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard.le
    linarith
  exact h1.trans (ht (v k) (Finset.mem_image_of_mem v (Finset.mem_univ k)))

/-- Contrapositive of `weighted_shift` for primitive counterexamples: for every `d ≥ 2`,
the total shift cost over coordinates not divisible by `d` is at least `d`. -/
theorem sum_cost_ge_of_counterexample {K : ℕ} {v : Fin K → ℕ}
    (H : HypH K) (hv : IsCounterexample v) (hp : IsPrimitive v)
    {d : ℕ} (hd : 2 ≤ d) :
    d ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ v i), cost K d (v i) := by
  have hE : ∃ i : Fin K, ¬ d ∣ v i := by
    by_contra hall
    push Not at hall
    have hd1 : d = 1 := hp d hall
    omega
  by_contra hlt
  push Not at hlt
  exact hv.2 (weighted_shift H v hv.1 d hd hE hlt)

/-- For every prime `p` with `2 * p ≤ K + 1`, a primitive counterexample under `HypH K`
has at least `p` coordinates not divisible by `p`. -/
theorem card_not_dvd_ge_of_prime {K : ℕ} {v : Fin K → ℕ}
    (H : HypH K) (hv : IsCounterexample v) (hp : IsPrimitive v)
    {p : ℕ} (hprime : p.Prime) (h2p : 2 * p ≤ K + 1) :
    p ≤ (Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i)).card := by
  have hcost := sum_cost_ge_of_counterexample H hv hp hprime.two_le
  have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i), cost K p (v i) = 1 := by
    intro i hi
    have hnd : ¬ p ∣ v i := (Finset.mem_filter.mp hi).2
    have hcop : Nat.gcd (v i) p = 1 := (hprime.coprime_iff_not_dvd.mpr hnd).symm
    unfold cost ceilDiv
    rw [hcop, mul_one, one_mul]
    have hp_pos : 0 < p := hprime.pos
    have hnum_ge : K + 1 ≤ 2 * p + (K + 1) - 1 := by omega
    have hnum_lt : 2 * p + (K + 1) - 1 < 2 * (K + 1) := by omega
    exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by omega)))
      ((Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr (by omega))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hcost
  exact hcost

/-! ## §4  Reduction of `D16` and `D17` to the 2-adic and 3-adic exponents -/

/-- **Reduction of `hD` at `K = 16`.**  To prove `D16 = 882161280 ∣ ∏ i, v i` for a
counterexample `v : Fin 16 → ℕ`, it suffices to prove `2^7 ∣ ∏ i, v i` and `3^4 ∣ ∏ i, v i`. -/
theorem D16_dvd_of_two_three {v : Fin 16 → ℕ}
    (hv : IsCounterexample v)
    (h2 : 2 ^ 7 ∣ ∏ i, v i) (h3 : 3 ^ 4 ∣ ∏ i, v i) :
    882161280 ∣ ∏ i, v i := by
  have hodd : 85085 ∣ ∏ i, v i := odd_primes_dvd_prod_16 hv
  have h23 : 2 ^ 7 * 3 ^ 4 ∣ ∏ i, v i :=
    (by decide : Nat.Coprime (2 ^ 7) (3 ^ 4)).mul_dvd_of_dvd_of_dvd h2 h3
  have hall : (2 ^ 7 * 3 ^ 4) * 85085 ∣ ∏ i, v i :=
    (by decide : Nat.Coprime (2 ^ 7 * 3 ^ 4) 85085).mul_dvd_of_dvd_of_dvd h23 hodd
  simpa [show (2 ^ 7 * 3 ^ 4) * 85085 = 882161280 by decide] using hall

/-- **Reduction of `hD` at `K = 17`.**  To prove `D17 = 1764322560 ∣ ∏ i, v i` for a
counterexample `v : Fin 17 → ℕ`, it suffices to prove `2^8 ∣ ∏ i, v i` and `3^4 ∣ ∏ i, v i`. -/
theorem D17_dvd_of_two_three {v : Fin 17 → ℕ}
    (hv : IsCounterexample v)
    (h2 : 2 ^ 8 ∣ ∏ i, v i) (h3 : 3 ^ 4 ∣ ∏ i, v i) :
    1764322560 ∣ ∏ i, v i := by
  have hodd : 85085 ∣ ∏ i, v i := odd_primes_dvd_prod_17 hv
  have h23 : 2 ^ 8 * 3 ^ 4 ∣ ∏ i, v i :=
    (by decide : Nat.Coprime (2 ^ 8) (3 ^ 4)).mul_dvd_of_dvd_of_dvd h2 h3
  have hall : (2 ^ 8 * 3 ^ 4) * 85085 ∣ ∏ i, v i :=
    (by decide : Nat.Coprime (2 ^ 8 * 3 ^ 4) 85085).mul_dvd_of_dvd_of_dvd h23 hodd
  simpa [show (2 ^ 8 * 3 ^ 4) * 85085 = 1764322560 by decide] using hall

end LonelyRunner
