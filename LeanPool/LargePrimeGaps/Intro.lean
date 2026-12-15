/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Tactic.NormNum.Prime

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import LeanPool.LargePrimeGaps.Defs

/-!
# §1.1: the two gap functions and the example `k = 113`

* `erdosGap_eq_max`: `f_E(k) = max (f_Sh(k), p - k)`, `p = n₁` the least prime `> k`.
* `erdosGap_113_ge`: `f_E(113) ≥ 14` (none of `114, …, 126` has a prime factor `> 113`).
* `shoreyGap_113_ge`: `f_Sh(113) ≥ 12` (`199` and `211` are prime and `200, …, 210` are
  `113`-smooth).
* `shoreyGap_113_eq_126`: `f_Sh(113) = f_Sh(126)`; `erdosGap_126_eq_shoreyGap`: `f_E(126) =
  f_Sh(126)`.
* `shoreyGap_113_of_table`, `erdosGap_113_of_table`: the published table value `f_E(126) = 12`
  (Bauer–Bennett, Najman, OEIS A213253), taken as the hypothesis `erdosGap 126 = 12`, gives
  `f_Sh(113) = 12` and `f_E(113) = 14`. The table value itself is not checked here.
-/

@[expose] public section

namespace LargePrimeGaps

/-- A prime `p > k` has a prime factor `> k`. -/
theorem hasPrimeFactorAbove_of_prime {k p : ℕ} (hp : p.Prime) (hk : k < p) :
    HasPrimeFactorAbove k p :=
  ⟨hp.pos, p, hp, hk, dvd_rfl⟩

/-- `n < 2(k+1)` has a prime factor `> k` only if `n` itself is a prime `> k`. -/
theorem not_hasPrimeFactorAbove {k n : ℕ} (h : n < 2 * (k + 1)) (hn : n ≤ k ∨ ¬ n.Prime) :
    ¬ HasPrimeFactorAbove k n := by
  rintro ⟨hn0, p, hp, hkp, m, rfl⟩
  rcases hn with h1 | h1
  · have := Nat.le_of_dvd hn0 (dvd_mul_right p m)
    omega
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp at hn0
      · rw [mul_one] at h1; exact h1 hp
    · nlinarith

/-- `n₁` is the least positive integer with a prime factor `> k`. -/
theorem bigFactorSeq_zero_le {k n : ℕ} (hn : HasPrimeFactorAbove k n) : bigFactorSeq k 0 ≤ n := by
  unfold bigFactorSeq; rw [Nat.nth_zero]; exact Nat.sInf_le hn

/-- If `p` is the least prime `> k` and `p < 2(k + 1)`, then `n₁ = p`. -/
theorem bigFactorSeq_zero_eq {k p : ℕ} (hp : p.Prime) (hkp : k < p) (hp2 : p < 2 * (k + 1))
    (hmin : ∀ n, k < n → n < p → ¬ n.Prime) : bigFactorSeq k 0 = p := by
  refine le_antisymm (bigFactorSeq_zero_le (hasPrimeFactorAbove_of_prime hp hkp)) ?_
  unfold bigFactorSeq; rw [Nat.nth_zero]
  refine le_csInf ⟨p, hasPrimeFactorAbove_of_prime hp hkp⟩ fun n hn => ?_
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt n k with h | h
  · exact not_hasPrimeFactorAbove (by omega) (Or.inl h) hn
  · exact not_hasPrimeFactorAbove (by omega) (Or.inr (hmin n h hlt)) hn

/-- **Erdős's and Shorey's functions**: `f_E(k) = max(f_Sh(k), p − k)`. -/
theorem erdosGap_eq_max (k : ℕ) :
    erdosGap k = max (shoreyGap k) ((bigFactorSeq k 0 - k : ℕ) : ℕ∞) := by
  classical
  have hinf := hasPrimeFactorAbove_infinite k
  have h0 : HasPrimeFactorAbove k (bigFactorSeq k 0) := Nat.nth_mem_of_infinite hinf 0
  have hk0 : k < bigFactorSeq k 0 := by
    obtain ⟨hpos, q, -, hkq, hqd⟩ := h0
    exact lt_of_lt_of_le hkq (Nat.le_of_dvd hpos hqd)
  apply le_antisymm
  · by_cases hT : shoreyGap k = ⊤
    · rw [hT]; simp
    obtain ⟨F, hF⟩ := ENat.ne_top_iff_exists.1 hT
    have hgap : ∀ i, bigFactorSeq k (i + 1) - bigFactorSeq k i ≤ F := fun i => by
      have : ((bigFactorSeq k (i + 1) - bigFactorSeq k i : ℕ) : ℕ∞) ≤ shoreyGap k :=
        le_iSup (fun i => ((bigFactorSeq k (i + 1) - bigFactorSeq k i : ℕ) : ℕ∞)) i
      rw [← hF] at this
      exact_mod_cast this
    have hmax : ((max F (bigFactorSeq k 0 - k) : ℕ) : ℕ∞) =
        max (F : ℕ∞) ((bigFactorSeq k 0 - k : ℕ) : ℕ∞) :=
      Monotone.map_max (fun a b h => by exact_mod_cast h)
    rw [← hF, ← hmax]
    apply erdosGap_le
    intro x hx
    set c := Nat.count (HasPrimeFactorAbove k) x
    have hyS : HasPrimeFactorAbove k (Nat.nth (HasPrimeFactorAbove k) c) :=
        Nat.nth_mem_of_infinite hinf c
    have hyx : x ≤ Nat.nth (HasPrimeFactorAbove k) c := by
      rw [Nat.nth_count_eq_sInf]
      obtain ⟨n, hn, hxn⟩ := hinf.exists_gt x
      exact (Nat.sInf_mem (s := {i | HasPrimeFactorAbove k i ∧ x ≤ i}) ⟨n, hn, hxn.le⟩).2
    obtain ⟨-, q, hq, hkq, hqd⟩ := hyS
    refine ⟨Nat.nth (HasPrimeFactorAbove k) c - x, ?_, q, hq, hkq, by rwa [Nat.add_sub_cancel' hyx]⟩
    rcases Nat.eq_zero_or_pos c with hc | hc
    · have : Nat.nth (HasPrimeFactorAbove k) c = bigFactorSeq k 0 := by rw [hc]; rfl
      rw [this] at hyx ⊢
      have := le_max_right F (bigFactorSeq k 0 - k)
      omega
    · obtain ⟨j, hj⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
      have hlt : Nat.nth (HasPrimeFactorAbove k) j < x := Nat.nth_lt_of_lt_count (by omega)
      have := hgap j
      have := le_max_left F (bigFactorSeq k 0 - k)
      unfold bigFactorSeq at *
      rw [hj] at hyx ⊢
      omega
  · unfold erdosGap
    refine le_iInf₂ fun f hf => max_le (shoreyGap_le hf) ?_
    obtain ⟨i, hi, q, hq, hkq, hqd⟩ := hf (k + 1) (by omega)
    have := bigFactorSeq_zero_le (k := k) ⟨by omega, q, hq, hkq, hqd⟩
    exact_mod_cast (by omega : bigFactorSeq k 0 - k ≤ f)

/-- `f_E(113) ≥ 14`: no prime `> 113` divides any of `114, …, 126`. -/
theorem erdosGap_113_ge : 14 ≤ erdosGap 113 := by
  unfold erdosGap
  refine le_iInf₂ fun f hf => ?_
  by_contra hlt
  rw [not_le] at hlt
  have hf14 : f < 14 := by exact_mod_cast hlt
  obtain ⟨i, hi, q, hq, hkq, hqd⟩ := hf 114 (by norm_num)
  have hi13 : i < 13 := by omega
  have hn : ¬ HasPrimeFactorAbove 113 (114 + i) :=
    not_hasPrimeFactorAbove (by omega) (Or.inr (by interval_cases i <;> norm_num))
  exact hn ⟨by omega, q, hq, hkq, hqd⟩

/-- `Nat.count` does not change across an interval without elements of `p`. -/
theorem count_eq_of_none {p : ℕ → Prop} [DecidablePred p] {a : ℕ} :
    ∀ b : ℕ, (∀ n, a ≤ n → n < a + b → ¬ p n) → Nat.count p (a + b) = Nat.count p a
  | 0, _ => rfl
  | b + 1, h => by
    have hn : ¬ p (a + b) := h _ (by omega) (by omega)
    rw [← add_assoc, Nat.count_succ]
    simp only [hn, ↓reduceIte, add_zero]
    exact count_eq_of_none b fun n h1 h2 => h n h1 (by omega)

/-- `f_Sh(113) ≥ 12`: `199` and `211` are consecutive integers with a prime factor `> 113`. -/
theorem shoreyGap_113_ge : 12 ≤ shoreyGap 113 := by
  classical
  have h199 : HasPrimeFactorAbove 113 199 :=
      hasPrimeFactorAbove_of_prime (by norm_num) (by norm_num)
  have h211 : HasPrimeFactorAbove 113 211 :=
      hasPrimeFactorAbove_of_prime (by norm_num) (by norm_num)
  have hc : Nat.count (HasPrimeFactorAbove 113) 211 =
      Nat.count (HasPrimeFactorAbove 113) 199 + 1 := by
    rw [show 211 = 200 + 11 from rfl, count_eq_of_none 11 fun n h1 h2 =>
      not_hasPrimeFactorAbove (by omega) (Or.inr (by interval_cases n <;> norm_num)),
      show 200 = 199 + 1 from rfl, Nat.count_succ]
    simp only [h199, ↓reduceIte]
  have e1 : bigFactorSeq 113 (Nat.count (HasPrimeFactorAbove 113) 199) = 199 := Nat.nth_count h199
  have e2 : bigFactorSeq 113 (Nat.count (HasPrimeFactorAbove 113) 199 + 1) = 211 := by
    rw [← hc]; exact Nat.nth_count h211
  have := le_iSup (fun i => ((bigFactorSeq 113 (i + 1) - bigFactorSeq 113 i : ℕ) : ℕ∞))
    (Nat.count (HasPrimeFactorAbove 113) 199)
  simp only [e1, e2] at this
  exact this

/-- `f_Sh(113) = f_Sh(126)`: there is no prime in `(113, 126]`. -/
theorem shoreyGap_113_eq_126 : shoreyGap 113 = shoreyGap 126 := by
  have : HasPrimeFactorAbove 113 = HasPrimeFactorAbove 126 := by
    funext n
    refine propext ⟨fun ⟨h0, p, hp, hkp, hpn⟩ => ⟨h0, p, hp, ?_, hpn⟩,
      fun ⟨h0, p, hp, hkp, hpn⟩ => ⟨h0, p, hp, by omega, hpn⟩⟩
    by_contra hle
    rw [not_lt] at hle
    interval_cases p <;> norm_num at hp
  unfold shoreyGap bigFactorSeq
  rw [this]

/-- `n₁ = 127` for `k = 113`. -/
theorem bigFactorSeq_113_zero : bigFactorSeq 113 0 = 127 :=
  bigFactorSeq_zero_eq (by norm_num) (by norm_num) (by norm_num)
    fun n h1 h2 => by interval_cases n <;> norm_num

/-- `n₁ = 127` for `k = 126`. -/
theorem bigFactorSeq_126_zero : bigFactorSeq 126 0 = 127 :=
  bigFactorSeq_zero_eq (by norm_num) (by norm_num) (by norm_num) fun n h1 h2 => by omega

/-- `f_E(126) = f_Sh(126)`, since `127` is prime. -/
theorem erdosGap_126_eq_shoreyGap : erdosGap 126 = shoreyGap 126 := by
  rw [erdosGap_eq_max, bigFactorSeq_126_zero]
  refine max_eq_left (le_trans ?_ (shoreyGap_113_eq_126 ▸ shoreyGap_113_ge))
  norm_num

/-- With the published table value `f_E(126) = 12` (Bauer–Bennett, Math. Comp. 77 (2008);
Najman, Arch. Math. 97 (2011); OEIS A213253): `f_Sh(113) = 12`. -/
theorem shoreyGap_113_of_table (h : erdosGap 126 = 12) : shoreyGap 113 = 12 := by
  rw [shoreyGap_113_eq_126, ← erdosGap_126_eq_shoreyGap, h]

/-- With the published table value `f_E(126) = 12`: `f_E(113) = 14`. -/
theorem erdosGap_113_of_table (h : erdosGap 126 = 12) : erdosGap 113 = 14 := by
  rw [erdosGap_eq_max, bigFactorSeq_113_zero, shoreyGap_113_of_table h]
  norm_num

end LargePrimeGaps
