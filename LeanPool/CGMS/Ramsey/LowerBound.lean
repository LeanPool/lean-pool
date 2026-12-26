/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.FiniteRamsey.RamseyNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.CGMS.Ramsey.BiasedLowerBound
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Explicit lower bounds for Ramsey numbers

The probabilistic lower bounds `2 ^ (k / 2) < R(k, k)` of Erdős and the off-diagonal bound
`exp ((s - 1) (t - 1) / (2 (s + t))) < R(s, t)` of Thomason, obtained from the biased first-moment
bound `SimpleGraph.lt_ramseyNumber_of_biased_choose` by choosing `n` as the integer part of the
claimed bound and `p = 1 / 2`, respectively `p = s / (s + t)`.

This file translates part of the Isabelle theory `Ramsey_Bounds.thy` (lines 752–905) from
L. C. Paulson's AFP entry *Ramsey Number Bounds*.

## Main declarations

* `SimpleGraph.two_rpow_half_lt_ramseyNumber`: `2 ^ (k / 2) < R(k, k)` for `3 ≤ k`
  (`RN_lower`).
* `SimpleGraph.two_rpow_half_lt_ramseyNumber_of_le`: `2 ^ (k / 2) < R(k, l)` for `3 ≤ k ≤ l`
  (`RN_lower_nodiag`).
* `SimpleGraph.exp_lt_ramseyNumber`: `exp ((s - 1) (t - 1) / (2 (s + t))) < R(s, t)` for
  `3 ≤ s, t` (`RN_lower_off_diag`).

## References

* [P. Erdős, *Some remarks on the theory of
  graphs*](https://doi.org/10.1090/S0002-9904-1947-08785-1)
* [L. C. Paulson, *Ramsey Number Bounds*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Ramsey_Bounds.html)
-/

public section

namespace SimpleGraph

private theorem two_mul_two_rpow_half_lt_factorial {k : ℕ} (hk : 3 ≤ k) :
    2 * (2 : ℝ) ^ ((k : ℝ) / 2) < (k.factorial : ℝ) := by
  have hsqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) < 3 / 2 := by
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h0 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hlt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
    linarith
  induction k, hk using Nat.le_induction with
  | base =>
    have : (2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) = 2 * 2 ^ ((1 : ℝ) / 2) := by
      rw [show (((3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]
    norm_num [Nat.factorial]
    linarith
  | succ k hk ih =>
    have hsplit : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) = 2 ^ ((k : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hpos : 0 < (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hsplit, Nat.factorial_succ]
    push_cast
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    nlinarith

private theorem diag_calc {k n : ℕ} (hk : 3 ≤ k) (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)) :
    (n.choose k : ℝ) * (1 / 2) ^ (k.choose 2) +
      (n.choose k : ℝ) * (1 - 1 / 2) ^ (k.choose 2) < 1 := by
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hC : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hnk : (n : ℝ) ^ k ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ k :=
    pow_le_pow_left₀ (by positivity) hn k
  have hexp : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ k = 2 ^ ((k : ℝ) / 2) * 2 ^ ((k.choose 2 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [Nat.cast_choose_two]
    ring
  have hhalf : (1 / 2 : ℝ) ^ (k.choose 2) = ((2 : ℝ) ^ ((k.choose 2 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_natCast, one_div, inv_pow]
  have h1 : (n.choose k : ℝ) * (1 / 2) ^ (k.choose 2) ≤ 2 ^ ((k : ℝ) / 2) / k.factorial := by
    have hp : 0 < (1 / 2 : ℝ) ^ (k.choose 2) := by positivity
    calc (n.choose k : ℝ) * (1 / 2) ^ (k.choose 2)
        ≤ (n : ℝ) ^ k / k.factorial * (1 / 2) ^ (k.choose 2) :=
          mul_le_mul_of_nonneg_right hC hp.le
      _ ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ k / k.factorial * (1 / 2) ^ (k.choose 2) := by
          gcongr
      _ = 2 ^ ((k : ℝ) / 2) / k.factorial := by
          rw [hexp, hhalf]
          have : (0 : ℝ) < 2 ^ ((k.choose 2 : ℕ) : ℝ) := by positivity
          field_simp
  have h2 := two_mul_two_rpow_half_lt_factorial hk
  have h3 : 2 * ((2 : ℝ) ^ ((k : ℝ) / 2) / k.factorial) < 1 := by
    rw [← mul_div_assoc, div_lt_one hfac]
    exact h2
  norm_num
  linarith

private theorem offdiag_calc {s t n : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hn : (n : ℝ) ≤ Real.exp (((s : ℝ) - 1) * ((t : ℝ) - 1) / (2 * ((s : ℝ) + t)))) :
    (n.choose s : ℝ) * ((s : ℝ) / (s + t)) ^ (s.choose 2) < 1 / 2 := by
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hst : (0 : ℝ) < s + t := by linarith
  set p : ℝ := (s : ℝ) / (s + t) with hp
  have hp0 : 0 < p := by positivity
  have hq : Real.exp ((t : ℝ) / (s + t)) * p < 1 := by
    have h1 : p = 1 - (t : ℝ) / (s + t) := by
      rw [hp]
      field_simp
      ring
    have h2 : p < Real.exp (-((t : ℝ) / (s + t))) := by
      rw [h1]
      exact Real.one_sub_lt_exp_neg (by positivity)
    rw [Real.exp_neg] at h2
    have := Real.exp_pos ((t : ℝ) / (s + t))
    calc Real.exp ((t : ℝ) / (s + t)) * p
        < Real.exp ((t : ℝ) / (s + t)) * (Real.exp ((t : ℝ) / (s + t)))⁻¹ :=
          mul_lt_mul_of_pos_left h2 this
      _ = 1 := mul_inv_cancel₀ this.ne'
  have hns : (n : ℝ) ^ s ≤ Real.exp ((t : ℝ) / (s + t)) ^ (s.choose 2) := by
    calc (n : ℝ) ^ s
        ≤ (Real.exp (((s : ℝ) - 1) * ((t : ℝ) - 1) / (2 * ((s : ℝ) + t)))) ^ s :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn s
      _ = Real.exp ((s.choose 2 : ℕ) * ((t : ℝ) / (s + t))) *
            Real.exp (s * (((s : ℝ) - 1) * ((t : ℝ) - 1) / (2 * ((s : ℝ) + t))) -
              (s.choose 2 : ℕ) * ((t : ℝ) / (s + t))) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]
          congr 1
          ring
      _ ≤ Real.exp ((s.choose 2 : ℕ) * ((t : ℝ) / (s + t))) * Real.exp 0 := by
          gcongr
          rw [Nat.cast_choose_two]
          field_simp
          nlinarith
      _ = Real.exp ((t : ℝ) / (s + t)) ^ (s.choose 2) := by
          rw [Real.exp_zero, mul_one, Real.exp_natCast_mul]
  have hB : (n : ℝ) ^ s * p ^ (s.choose 2) < 1 := by
    calc (n : ℝ) ^ s * p ^ (s.choose 2)
        ≤ Real.exp ((t : ℝ) / (s + t)) ^ (s.choose 2) * p ^ (s.choose 2) :=
          mul_le_mul_of_nonneg_right hns (by positivity)
      _ = (Real.exp ((t : ℝ) / (s + t)) * p) ^ (s.choose 2) := (mul_pow _ _ _).symm
      _ < 1 := pow_lt_one₀ (by positivity) hq (by
          rw [Nat.choose_two_right]
          have : 3 ≤ s * (s - 1) := by
            calc 3 ≤ 3 * 2 := by norm_num
              _ ≤ s * (s - 1) := Nat.mul_le_mul hs (by omega)
          omega)
  have hfac : (6 : ℝ) ≤ s.factorial := by
    have : (3).factorial ≤ s.factorial := Nat.factorial_le hs
    exact_mod_cast this
  have hC : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  calc (n.choose s : ℝ) * p ^ (s.choose 2)
      ≤ (n : ℝ) ^ s / s.factorial * p ^ (s.choose 2) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ((n : ℝ) ^ s * p ^ (s.choose 2)) / s.factorial := by ring
    _ ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
    _ < 1 / 2 := by norm_num

/-- **Thomason's example** (`RN_lower_off_diag`): for `3 ≤ s` and `3 ≤ t`,
`exp ((s - 1) (t - 1) / (2 (s + t))) < R(s, t)`. -/
theorem exp_lt_ramseyNumber {s t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t) :
    Real.exp (((s : ℝ) - 1) * ((t : ℝ) - 1) / (2 * ((s : ℝ) + t))) < ramseyNumber ![s, t] := by
  set E : ℝ := ((s : ℝ) - 1) * ((t : ℝ) - 1) / (2 * ((s : ℝ) + t)) with hE
  have hn : ((⌊Real.exp E⌋₊ : ℕ) : ℝ) ≤ Real.exp E := Nat.floor_le (Real.exp_pos E).le
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 := offdiag_calc hs ht hn
  have hE' : E = ((t : ℝ) - 1) * ((s : ℝ) - 1) / (2 * ((t : ℝ) + s)) := by
    rw [hE]
    ring_nf
  have h2 := offdiag_calc (n := ⌊Real.exp E⌋₊) ht hs (by rw [← hE']; exact hn)
  have hp : (1 : ℝ) - (s : ℝ) / (s + t) = (t : ℝ) / (t + s) := by
    field_simp
    ring
  have hlt : ⌊Real.exp E⌋₊ < ramseyNumber ![s, t] := by
    apply lt_ramseyNumber_of_biased_choose _ s t ((s : ℝ) / (s + t))
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [hp]
      linarith
  have : Real.exp E < (⌊Real.exp E⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (⌊Real.exp E⌋₊ : ℝ) + 1 ≤ ramseyNumber ![s, t] := by
    exact_mod_cast hlt
  linarith

/-- **Erdős's lower bound** (`RN_lower`): for `3 ≤ k`, `2 ^ (k / 2) < R(k, k)`. -/
theorem two_rpow_half_lt_ramseyNumber {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) / 2) < ramseyNumber ![k, k] := by
  have hn : ((⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
    Nat.floor_le (by positivity)
  have hlt : ⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊ < ramseyNumber ![k, k] :=
    lt_ramseyNumber_of_biased_choose _ k k (1 / 2) (by norm_num) (by norm_num) (diag_calc hk hn)
  have : (2 : ℝ) ^ ((k : ℝ) / 2) < (⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcast : (⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊ : ℝ) + 1 ≤ ramseyNumber ![k, k] := by
    exact_mod_cast hlt
  linarith

/-- `RN_lower_nodiag`: for `3 ≤ k ≤ l`, `2 ^ (k / 2) < R(k, l)`. -/
theorem two_rpow_half_lt_ramseyNumber_of_le {k l : ℕ} (hk : 3 ≤ k) (hkl : k ≤ l) :
    (2 : ℝ) ^ ((k : ℝ) / 2) < ramseyNumber ![k, l] :=
  lt_of_lt_of_le (two_rpow_half_lt_ramseyNumber hk) (by exact_mod_cast ramseyNumber_mono_right hkl)

end SimpleGraph
