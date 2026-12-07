/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Binomial tail bounds and the strong law of large numbers

Section 7 of Xiang Huang, Jack H. Lutz, Elvira Mayordomo and Donald M. Stull, *Selection and
Agafonov's theorem* (manuscript, 2019; cited as HLMS): Lemma 7.2 (`one_sub_lt_exp_neg`), the
binomial point bounds of Lemmas 7.3 and 7.4 (`pmass_upper_lt`, `pmass_lower_lt`), the
deviation bounds of Lemmas 7.5 and 7.6 (`measure_window_deviation_le`, `measure_deviation_le`,
`measure_deviation_le_exp`) and the strong law of Theorem 7.7 (`ae_tendsto_count_div`), proved
through Lemma 7.6 and the Borel–Cantelli lemma. The measure statements hold for every measure
with the Bernoulli prefix law (`HasPrefixLaw`); `Agafonov.BinomialTailBernoulli` states them for
the product measure `α.bernoulli`.
-/

@[expose] public section



namespace Agafonov.HLMSBinomialTail
open Real Filter Topology MeasureTheory
open scoped BigOperators

/-- HLMS Lemma 7.2: `1 - x < exp (-x)` for every `x ≠ 0`. -/
theorem one_sub_lt_exp_neg {x : ℝ} (hx : x ≠ 0) : 1 - x < exp (-x) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx)
  linarith

theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- The binomial point mass `p(N, k) = C(N, k) a^k (1 - a)^(N - k)`. -/
noncomputable def pmass (a : ℝ) (N k : ℕ) : ℝ :=
  (N.choose k : ℝ) * a ^ k * (1 - a) ^ (N - k)

theorem pmass_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N k : ℕ) : 0 ≤ pmass a N k := by
  unfold pmass
  have : 0 ≤ 1 - a := by linarith
  positivity

theorem pmass_eq_zero_of_lt {a : ℝ} {N k : ℕ} (h : N < k) : pmass a N k = 0 := by
  simp [pmass, Nat.choose_eq_zero_of_lt h]

theorem sum_pmass (a : ℝ) (N : ℕ) : ∑ k ∈ Finset.range (N + 1), pmass a N k = 1 := by
  have h := add_pow a (1 - a) N
  rw [show a + (1 - a) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold pmass
  ring

theorem pmass_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N k : ℕ) : pmass a N k ≤ 1 := by
  rcases lt_or_ge N k with h | h
  · rw [pmass_eq_zero_of_lt h]; norm_num
  · rw [← sum_pmass a N]
    exact Finset.single_le_sum (fun i _ => pmass_nonneg ha0 ha1 N i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- The ratio identity between consecutive binomial point masses. -/
theorem pmass_succ_mul (a : ℝ) (N k : ℕ) :
    pmass a N (k + 1) * ((k + 1) * (1 - a)) = pmass a N k * (((N - k : ℕ) : ℝ) * a) := by
  rcases lt_or_ge k N with h | h
  · have hc := Nat.choose_succ_right_eq N k
    have hc' : (N.choose (k + 1) : ℝ) * (k + 1) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hNk : N - k = (N - (k + 1)) + 1 := by omega
    unfold pmass
    rw [hNk, pow_succ, pow_succ]
    calc (N.choose (k + 1) : ℝ) * (a ^ k * a) * (1 - a) ^ (N - (k + 1)) * ((k + 1) * (1 - a))
        = ((N.choose (k + 1) : ℝ) * (k + 1)) * (a ^ k * (1 - a) ^ (N - (k + 1)) * (1 - a))
          * a := by ring
      _ = ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) * (a ^ k * (1 - a) ^ (N - (k + 1)) * (1 - a))
          * a := by rw [hc']
      _ = _ := by rw [hNk]; ring
  · have h1 : N - k = 0 := by omega
    rw [pmass_eq_zero_of_lt (by omega : N < k + 1), h1]
    simp

/-! ### The window `N = ⌊n / a⌋₊` -/

section Window
variable {a : ℝ}

theorem floor_mul_le (ha0 : 0 < a) (n : ℕ) : (⌊(n : ℝ) / a⌋₊ : ℝ) * a ≤ n := by
  have h := Nat.floor_le (div_nonneg (Nat.cast_nonneg n) ha0.le)
  exact (le_div_iff₀ ha0).mp h

theorem lt_floor_add_one_mul (ha0 : 0 < a) (n : ℕ) :
    (n : ℝ) < ((⌊(n : ℝ) / a⌋₊ : ℝ) + 1) * a := by
  have h := Nat.lt_floor_add_one ((n : ℝ) / a)
  exact (div_lt_iff₀ ha0).mp h

theorem le_floor_div (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) : n ≤ ⌊(n : ℝ) / a⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ ha0]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg n)

end Window

/-! ### HLMS Lemma 7.3: the upper point bound -/

section Upper
variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n)
include ha0 ha1 hn

theorem pmass_upper_step (i : ℕ) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n + i + 1) ≤
      pmass a ⌊(n : ℝ) / a⌋₊ (n + i) * exp (-((i : ℝ) * a) / (n * (1 - a))) := by
  set N := ⌊(n : ℝ) / a⌋₊ with hNdef
  have hNa : (N : ℝ) * a ≤ n := floor_mul_le ha0 n
  have hp0 : 0 ≤ pmass a N (n + i) := pmass_nonneg ha0.le ha1.le N _
  rcases lt_or_ge (n + i) N with hk | hk
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : 0 < (n : ℝ) * (1 - a) := mul_pos (by linarith) (by linarith)
    have h1a : (1 : ℝ) - a ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hid := pmass_succ_mul a N (n + i)
    rw [Nat.cast_sub hk.le] at hid
    push_cast at hid
    set t : ℝ := ((n : ℝ) * (1 - a) - i * a) / (n * (1 - a)) with ht
    have htD : t * ((n : ℝ) * (1 - a)) = n * (1 - a) - i * a := by
      rw [ht]; field_simp
    have hNk : ((N : ℝ) - (n + i)) * a ≤ t * ((n : ℝ) * (1 - a)) := by
      rw [htD]
      linarith only [hNa]
    have hkR : ((n : ℝ) + i) < N := by exact_mod_cast hk
    have hpos : 0 < ((N : ℝ) - (n + i)) * a := mul_pos (by linarith) ha0
    have htpos : 0 ≤ t := nonneg_of_mul_nonneg_left (hpos.le.trans hNk) hD
    have hte : t ≤ exp (-((i : ℝ) * a) / (n * (1 - a))) := by
      have : t = 1 - (i : ℝ) * a / (n * (1 - a)) := by
        rw [ht]; field_simp
      rw [this, neg_div]
      exact one_sub_le_exp_neg _
    have hden : 0 < ((n : ℝ) + i + 1) * (1 - a) := mul_pos (by positivity) (by linarith)
    have hmain : pmass a N (n + i + 1) ≤ pmass a N (n + i) * t := by
      refine le_of_mul_le_mul_right ?_ hden
      rw [hid, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp0
      calc ((N : ℝ) - (n + i)) * a ≤ t * ((n : ℝ) * (1 - a)) := hNk
        _ ≤ t * (((n : ℝ) + i + 1) * (1 - a)) := by
          apply mul_le_mul_of_nonneg_left _ htpos
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith
    exact hmain.trans (mul_le_mul_of_nonneg_left hte hp0)
  · rw [pmass_eq_zero_of_lt (by omega)]
    exact mul_nonneg hp0 (exp_pos _).le

theorem pmass_upper_iter (j : ℕ) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n + j) ≤
      pmass a ⌊(n : ℝ) / a⌋₊ n *
        exp (-((j : ℝ) * ((j : ℝ) - 1) * a) / (2 * n * (1 - a))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := pmass_upper_step ha0 ha1 hn j
    rw [← add_assoc]
    refine hs.trans ?_
    calc pmass a ⌊(n : ℝ) / a⌋₊ (n + j) * exp (-((j : ℝ) * a) / (n * (1 - a)))
        ≤ pmass a ⌊(n : ℝ) / a⌋₊ n *
            exp (-((j : ℝ) * ((j : ℝ) - 1) * a) / (2 * n * (1 - a))) *
            exp (-((j : ℝ) * a) / (n * (1 - a))) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = _ := by
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : (1 : ℝ) - a ≠ 0 := by linarith
        have h2 : (n : ℝ) ≠ 0 := by linarith
        rw [mul_assoc, ← exp_add]
        congr 2
        push_cast
        field_simp
        ring

/-- HLMS Lemma 7.3 (with `r = 1 / a`): `p(⌊n r⌋, n + j) < exp (-j² / (4 n r))` for `j ≥ 2`. -/
theorem pmass_upper_lt {j : ℕ} (hj : 2 ≤ j) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n + j) < exp (-((j : ℝ) ^ 2 * a) / (4 * n)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  refine (pmass_upper_iter ha0 ha1 hn j).trans_lt ?_
  have hp := pmass_le_one ha0.le ha1.le ⌊(n : ℝ) / a⌋₊ n
  refine lt_of_le_of_lt (mul_le_of_le_one_left (exp_pos _).le hp) ?_
  rw [exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff,
    div_lt_div_iff₀ (by positivity) (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
  have hjpos : (0 : ℝ) < j := by linarith only [hjR]
  have key : (j : ℝ) * (1 - a) < 2 * ((j : ℝ) - 1) := by
    calc
      (j : ℝ) * (1 - a) < j := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 ha0) hjpos
      _ ≤ 2 * ((j : ℝ) - 1) := by linarith only [hjR]
  have hpos : 0 < 2 * (j : ℝ) * a * n := by positivity
  have hscaled := mul_lt_mul_of_pos_left key hpos
  linarith only [hscaled]

end Upper

/-! ### HLMS Lemma 7.4: the lower point bound -/

section Lower
variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n)
include ha0 ha1 hn

theorem pmass_lower_step (i : ℕ) (hi : i + 1 ≤ n) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n - i - 1) ≤
      pmass a ⌊(n : ℝ) / a⌋₊ (n - i) * exp (-((i : ℝ) / n)) := by
  set N := ⌊(n : ℝ) / a⌋₊ with hNdef
  have hN1 : (n : ℝ) < ((N : ℝ) + 1) * a := lt_floor_add_one_mul ha0 n
  have hnN : n ≤ N := le_floor_div ha0 ha1.le n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set k := n - i - 1 with hkdef
  have hki : k + 1 + i = n := by omega
  have hk1 : n - i = k + 1 := by omega
  rw [hk1]
  have hkN : k < N := by omega
  have hkiR : (k : ℝ) + 1 + i = n := by exact_mod_cast hki
  have hid := pmass_succ_mul a N k
  rw [Nat.cast_sub hkN.le] at hid
  have hp1 : 0 ≤ pmass a N (k + 1) := pmass_nonneg ha0.le ha1.le N _
  have hkNR : (k : ℝ) < N := by exact_mod_cast hkN
  have hpos : 0 < ((N : ℝ) - k) * a := mul_pos (by linarith) ha0
  set t : ℝ := ((k : ℝ) + 1) / n with ht
  have hte : t ≤ exp (-((i : ℝ) / n)) := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have : t = 1 - (i : ℝ) / n := by
      rw [ht]; field_simp; linarith
    rw [this]
    exact one_sub_le_exp_neg _
  have hkey : (n : ℝ) * (1 - a) ≤ ((N : ℝ) - k) * a := by
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hk_le : (k : ℝ) + 1 ≤ n := by linarith only [hkiR, hi0]
    have hscaled := mul_le_mul_of_nonneg_right hk_le ha0.le
    linarith only [hN1, hscaled]
  have hmain : pmass a N k ≤ pmass a N (k + 1) * t := by
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← hid, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp1
    rw [ht, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    calc ((k : ℝ) + 1) * (1 - a) * n = ((k : ℝ) + 1) * ((n : ℝ) * (1 - a)) := by ring
      _ ≤ ((k : ℝ) + 1) * (((N : ℝ) - k) * a) := mul_le_mul_of_nonneg_left hkey hk0
  exact hmain.trans (mul_le_mul_of_nonneg_left hte hp1)

theorem pmass_lower_iter (j : ℕ) (hj : j ≤ n) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n - j) ≤
      pmass a ⌊(n : ℝ) / a⌋₊ n * exp (-((j : ℝ) * ((j : ℝ) - 1)) / (2 * n)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := pmass_lower_step ha0 ha1 hn j hj
    rw [show n - (j + 1) = n - j - 1 by omega]
    refine hs.trans ?_
    calc pmass a ⌊(n : ℝ) / a⌋₊ (n - j) * exp (-((j : ℝ) / n))
        ≤ pmass a ⌊(n : ℝ) / a⌋₊ n * exp (-((j : ℝ) * ((j : ℝ) - 1)) / (2 * n)) *
            exp (-((j : ℝ) / n)) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le
      _ = _ := by
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : (n : ℝ) ≠ 0 := by linarith
        rw [mul_assoc, ← exp_add]
        congr 2
        push_cast
        field_simp
        ring

/-- HLMS Lemma 7.4 (the printed statement lacks its `<`):
`p(⌊n r⌋, n - j) < exp (-j² / (4 n r))` for `2 ≤ j ≤ n`. -/
theorem pmass_lower_lt {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    pmass a ⌊(n : ℝ) / a⌋₊ (n - j) < exp (-((j : ℝ) ^ 2 * a) / (4 * n)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  refine (pmass_lower_iter ha0 ha1 hn j hjn).trans_lt ?_
  have hp := pmass_le_one ha0.le ha1.le ⌊(n : ℝ) / a⌋₊ n
  refine lt_of_le_of_lt (mul_le_of_le_one_left (exp_pos _).le hp) ?_
  rw [exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hjpos : (0 : ℝ) < j := by linarith only [hjR]
  have key : (j : ℝ) * a < 2 * ((j : ℝ) - 1) := by
    calc
      (j : ℝ) * a < j := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left ha1 hjpos
      _ ≤ 2 * ((j : ℝ) - 1) := by linarith only [hjR]
  have hpos : 0 < 2 * (j : ℝ) * n := by positivity
  have hscaled := mul_lt_mul_of_pos_left key hpos
  linarith only [hscaled]

end Lower

/-! ### Pascal recursion for the point masses -/

theorem pmass_succ_zero (a : ℝ) (m : ℕ) : pmass a (m + 1) 0 = (1 - a) * pmass a m 0 := by
  simp [pmass, pow_succ]
  ring

theorem pmass_succ_succ (a : ℝ) (m k : ℕ) :
    pmass a (m + 1) (k + 1) = a * pmass a m k + (1 - a) * pmass a m (k + 1) := by
  unfold pmass
  rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
  push_cast
  rcases lt_or_ge k m with h | h
  · rw [show m - k = (m - (k + 1)) + 1 by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), show m - k = 0 by omega,
      show m - (k + 1) = 0 by omega]
    ring

/-! ### Block measure: the binomial law of the letter count -/

/-- The number of occurrences of the letter `c` in a block `w`. -/
def count {b m : ℕ} (c : Fin b) (w : Fin m → Fin b) : ℕ :=
  (Finset.univ.filter (fun i => w i = c)).card

theorem count_cons {b m : ℕ} (c d : Fin b) (v : Fin m → Fin b) :
    count c (Fin.cons d v : Fin (m + 1) → Fin b) = (if d = c then 1 else 0) + count c v := by
  unfold count
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

theorem count_le {b m : ℕ} (c : Fin b) (w : Fin m → Fin b) : count c w ≤ m := by
  unfold count
  exact (Finset.card_filter_le _ _).trans (by simp)

section BlockLaw
variable {b : ℕ}

theorem sum_ite_count_eq (α : LetterDistribution b) (c : Fin b) (m k : ℕ) :
    (∑ w : Fin m → Fin b, if count c w = k then ∏ i, α.prob (w i) else 0) =
      pmass (α.prob c) m k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [count, pmass]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin b)).sum_comp, Fintype.sum_prod_type]
    have he : ∀ p : Fin b × (Fin m → Fin b),
        (Fin.consEquiv (fun _ : Fin (m + 1) => Fin b)) p =
          (Fin.cons p.1 p.2 : Fin (m + 1) → Fin b) := fun _ => rfl
    simp only [he, count_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hrow : ∀ d : Fin b,
        (∑ v : Fin m → Fin b, if (if d = c then 1 else 0) + count c v = k then
          α.prob d * ∏ i, α.prob (v i) else 0) =
        α.prob d * ∑ v : Fin m → Fin b, if (if d = c then 1 else 0) + count c v = k then
          ∏ i, α.prob (v i) else 0 := by
      intro d
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    simp_rw [hrow]
    rw [Fintype.sum_eq_add_sum_compl c]
    have hcompl : ∀ d ∈ ({c} : Finset (Fin b))ᶜ,
        α.prob d * (∑ v : Fin m → Fin b, if (if d = c then 1 else 0) + count c v = k then
          ∏ i, α.prob (v i) else 0) = α.prob d * pmass (α.prob c) m k := by
      intro d hd
      have hdc : d ≠ c := by simpa using hd
      simp only [hdc, ite_false, zero_add, ih]
    rw [Finset.sum_congr rfl hcompl, ← Finset.sum_mul]
    have hsum : ∑ d ∈ ({c} : Finset (Fin b))ᶜ, α.prob d = 1 - α.prob c := by
      have h := α.sum_eq_one
      rw [Fintype.sum_eq_add_sum_compl c] at h
      linarith
    rw [hsum]
    simp only [ite_true]
    cases k with
    | zero =>
      simp only [show ∀ x : ℕ, (1 + x = 0) = False from fun x => by simp, ite_false,
        Finset.sum_const_zero, mul_zero, zero_add]
      rw [pmass_succ_zero]
    | succ k =>
      have hk : ∀ x : ℕ, (1 + x = k + 1) = (x = k) := fun x => by
        apply propext; omega
      simp only [hk, ih]
      rw [pmass_succ_succ]

/-- The binomial law of the letter count in a block of length `m`. -/
theorem sum_wordMass_count_eq (α : LetterDistribution b) (c : Fin b) (m k : ℕ) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin b => count c w = k),
      α.wordMass (List.ofFn w) = pmass (α.prob c) m k := by
  rw [Finset.sum_filter]
  simp only [LetterDistribution.wordMass_ofFn]
  exact sum_ite_count_eq α c m k

end BlockLaw

/-! ### HLMS Lemma 7.5: deviations on the window `⌊n / a⌋₊` -/

/-- A measure on infinite sequences has the Bernoulli prefix law of `α` when every event that
depends only on the first `n` symbols has the summed product mass of its words.  The genuine
Bernoulli measure satisfies this: `fun n P _ => α.bernoulli_prefix_predicate n P`
(see `Agafonov.WeightedOccupationAlmostSure`). -/
def HasPrefixLaw {b : ℕ} (α : LetterDistribution b) (μ : Measure (ℕ → Fin b)) : Prop :=
  ∀ (n : ℕ) (P : (Fin n → Fin b) → Prop) [DecidablePred P],
    μ {x | P (fun i => x i)} =
      ENNReal.ofReal (∑ w ∈ Finset.univ.filter P, α.wordMass (List.ofFn w))

theorem exp_tail_le {a n ε j : ℝ} (ha0 : 0 < a) (hn : 0 < n) (hε : 0 ≤ n * ε)
    (hj : n * ε < j) : exp (-(j ^ 2 * a) / (4 * n)) ≤ exp (-(n * ε ^ 2 * a / 4)) := by
  rw [exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have hsq : (n * ε) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ hε hj.le 2
  have := mul_le_mul_of_nonneg_right hsq ha0.le
  nlinarith

/-- Each point mass far from the centre `n` is below the Lemma 7.5 bound. -/
theorem pmass_far_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (h2 : 2 ≤ (n : ℝ) * ε) {k : ℕ} (hk : (n : ℝ) * ε < |(k : ℝ) - n|) :
    pmass a ⌊(n : ℝ) / a⌋₊ k ≤ exp (-(n * ε ^ 2 * a / 4)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt n k with hnk | hnk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have hjR : (n : ℝ) * ε < j := by
      have : |((n + j : ℕ) : ℝ) - n| = j := by push_cast; simp
      rwa [this] at hk
    have hj2 : 2 ≤ j := by
      have : (2 : ℝ) < j := by linarith
      exact_mod_cast this.le
    exact (pmass_upper_lt ha0 ha1 hn hj2).le.trans (exp_tail_le ha0 hnR (by linarith) hjR)
  · obtain ⟨j, hj⟩ : ∃ j, k = n - j ∧ j ≤ n := ⟨n - k, by omega, by omega⟩
    obtain ⟨rfl, hjn⟩ := hj
    have hjR : (n : ℝ) * ε < j := by
      have hcast : ((n - j : ℕ) : ℝ) = n - j := Nat.cast_sub hjn
      have : |((n - j : ℕ) : ℝ) - n| = j := by
        rw [hcast]; simp
      rwa [this] at hk
    have hj2 : 2 ≤ j := by
      have : (2 : ℝ) < j := by linarith
      exact_mod_cast this.le
    exact (pmass_lower_lt ha0 ha1 hn hj2 hjn).le.trans
      (exp_tail_le ha0 hnR (by linarith) hjR)

/-- The finite sum behind HLMS Lemma 7.5. -/
theorem sum_far_wordMass_le {b : ℕ} (α : LetterDistribution b) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (h2 : 2 ≤ (n : ℝ) * ε) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin ⌊(n : ℝ) / α.prob c⌋₊ → Fin b =>
        (n : ℝ) * ε < |(count c w : ℝ) - n|), α.wordMass (List.ofFn w) ≤
      ((⌊(n : ℝ) / α.prob c⌋₊ : ℝ) + 1) * exp (-(n * ε ^ 2 * α.prob c / 4)) := by
  classical
  set a := α.prob c with ha
  set N := ⌊(n : ℝ) / a⌋₊ with hN
  set T := (Finset.range (N + 1)).filter (fun k : ℕ => (n : ℝ) * ε < |(k : ℝ) - n|) with hT
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Fin N → Fin b =>
      (n : ℝ) * ε < |(count c w : ℝ) - n|), count c w ∈ T := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [hT, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (count_le c w), hw⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ T, (∑ w ∈ (Finset.univ.filter (fun w : Fin N → Fin b =>
      (n : ℝ) * ε < |(count c w : ℝ) - n|)) with count c w = k, α.wordMass (List.ofFn w)) =
      pmass a N k := by
    intro k hk
    simp only [hT, Finset.mem_filter] at hk
    rw [Finset.filter_filter, ← sum_wordMass_count_eq α c N k]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hk.2, h⟩
  rw [Finset.sum_congr rfl hfib]
  have hB : ∀ k ∈ T, pmass a N k ≤ exp (-(n * ε ^ 2 * a / 4)) := by
    intro k hk
    simp only [hT, Finset.mem_filter] at hk
    exact pmass_far_le hc0 hc1 hn h2 hk.2
  refine (Finset.sum_le_sum hB).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have : T.card ≤ N + 1 := (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast this

/-- HLMS Lemma 7.5, corrected: the bound is `(⌊n r⌋ + 1) exp (-n ε² / (4 r))`, i.e.
`(⌊n r⌋ + 1) (1 + c₁)^(-n)` with `1 + c₁ = exp (ε² / (4 r))`. -/
theorem measure_window_deviation_le {b : ℕ} (α : LetterDistribution b)
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      μ {x | (n : ℝ) * ε < |(count c (fun i : Fin ⌊(n : ℝ) / α.prob c⌋₊ => x i) : ℝ) - n|} ≤
        ENNReal.ofReal (((⌊(n : ℝ) / α.prob c⌋₊ : ℝ) + 1) *
          exp (-(n * ε ^ 2 * α.prob c / 4))) := by
  classical
  obtain ⟨n0, hn0⟩ := exists_nat_ge (2 / ε)
  filter_upwards [eventually_ge_atTop (max n0 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h2 : 2 ≤ (n : ℝ) * ε := by
    have : (n0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
    have h := (div_le_iff₀ hε).mp (hn0.trans this)
    linarith
  have h := hμ ⌊(n : ℝ) / α.prob c⌋₊
    (fun w => (n : ℝ) * ε < |(count c w : ℝ) - n|)
  refine (le_of_eq h).trans ?_
  exact ENNReal.ofReal_le_ofReal (sum_far_wordMass_le α c hc0 hc1 hn1 h2)

/-! ### HLMS Lemma 7.6: deviations on every block length -/

theorem count_prefix_eq_sum {b : ℕ} (c : Fin b) (x : ℕ → Fin b) (m : ℕ) :
    count c (fun i : Fin m => x i) = ∑ i ∈ Finset.range m, if x i = c then 1 else 0 := by
  unfold count
  rw [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if x i = c then 1 else 0) m

/-- Counts along a longer prefix grow by at most the number of added symbols. -/
theorem count_prefix_le {b : ℕ} (c : Fin b) (x : ℕ → Fin b) {N m : ℕ} (h : N ≤ m) :
    count c (fun i : Fin N => x i) ≤ count c (fun i : Fin m => x i) ∧
      count c (fun i : Fin m => x i) ≤ count c (fun i : Fin N => x i) + (m - N) := by
  rw [count_prefix_eq_sum, count_prefix_eq_sum, ← Finset.sum_range_add_sum_Ico _ h]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  calc (∑ i ∈ Finset.Ico N m, if x i = c then 1 else 0) ≤ ∑ _i ∈ Finset.Ico N m, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = m - N := by simp

/-- The deviation event at length `m` sits inside the Lemma 7.5 event of the window
`⌊n / a⌋₊ ≤ m` with `n = ⌊m a⌋₊`, once `m ε / 2 ≥ 2 + 1 / a`. -/
theorem deviation_subset {b : ℕ} (c : Fin b) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 + 1 / a ≤ (m : ℝ) * ε / 2) :
    {x : ℕ → Fin b | (m : ℝ) * ε < |(count c (fun i : Fin m => x i) : ℝ) - m * a|} ⊆
      {x | (⌊(m : ℝ) * a⌋₊ : ℝ) * (ε / 2) <
        |(count c (fun i : Fin ⌊(⌊(m : ℝ) * a⌋₊ : ℝ) / a⌋₊ => x i) : ℝ) - ⌊(m : ℝ) * a⌋₊|} := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  set n := ⌊(m : ℝ) * a⌋₊ with hn
  set N := ⌊(n : ℝ) / a⌋₊ with hN
  have hma0 : 0 ≤ (m : ℝ) * a := mul_nonneg (Nat.cast_nonneg m) ha0.le
  have hn_le : (n : ℝ) ≤ m * a := Nat.floor_le hma0
  have hn_gt : (m : ℝ) * a < n + 1 := Nat.lt_floor_add_one _
  have hNa : (N : ℝ) * a ≤ n := floor_mul_le ha0 n
  have hN1 : (n : ℝ) < ((N : ℝ) + 1) * a := lt_floor_add_one_mul ha0 n
  have hNm : (N : ℝ) ≤ m := by
    have : (N : ℝ) * a ≤ m * a := hNa.trans hn_le
    exact le_of_mul_le_mul_right this ha0
  have hNmN : N ≤ m := by exact_mod_cast hNm
  have hd : ((m : ℝ) - N) * a < 1 + a := by linarith only [hn_gt, hN1]
  have hd' : (m : ℝ) - N < 1 / a + 1 := by
    have : (m : ℝ) - N < (1 + a) / a := by rw [lt_div_iff₀ ha0]; linarith
    rwa [add_div, div_self ha0.ne'] at this
  obtain ⟨hc1, hc2⟩ := count_prefix_le c x hNmN
  have hc1R : (count c (fun i : Fin N => x i) : ℝ) ≤ count c (fun i : Fin m => x i) := by
    exact_mod_cast hc1
  have hc2R : (count c (fun i : Fin m => x i) : ℝ) ≤
      count c (fun i : Fin N => x i) + ((m : ℝ) - N) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc2
    push_cast [Nat.cast_sub hNmN] at this
    linarith
  have hnm : (n : ℝ) * (ε / 2) ≤ m * ε / 2 := by
    have hma : (m : ℝ) * a ≤ m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1.le (Nat.cast_nonneg m)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hn_le.trans hma) (by positivity)
  have hinv : 0 < 1 / a := by positivity
  rcases lt_abs.mp hx with h | h
  · exact lt_abs.mpr (Or.inl (by linarith))
  · exact lt_abs.mpr (Or.inr (by linarith))

/-- HLMS Lemma 7.6, corrected, in exponential form: the bound is `m exp (-C m)` with a
constant `C > 0` independent of `m`. -/
theorem measure_deviation_le_exp {b : ℕ} (α : LetterDistribution b)
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      μ {x | (m : ℝ) * ε < |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} ≤
        ENNReal.ofReal (m * exp (-(C * m))) := by
  set a := α.prob c with ha
  have hε2 : 0 < ε / 2 := by positivity
  set κ : ℝ := (ε / 2) ^ 2 * a / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ * a / 2, by positivity, ?_⟩
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp (measure_window_deviation_le α hμ c hc0 hc1 hε2)
  obtain ⟨M, hM⟩ := exists_nat_ge
    ((n1 : ℝ) / a + (2 + 1 / a) * 2 / ε + 2 * (1 + κ) / (κ * a) + 1)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hmR : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hpos1 : 0 ≤ (n1 : ℝ) / a := by positivity
  have hpos2 : 0 ≤ (2 + 1 / a) * 2 / ε := by positivity
  have hpos3 : 0 ≤ 2 * (1 + κ) / (κ * a) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  -- the three largeness conditions
  have hA : n1 ≤ ⌊(m : ℝ) * a⌋₊ := by
    apply Nat.le_floor
    have : (n1 : ℝ) / a ≤ m := by linarith
    rwa [div_le_iff₀ hc0] at this
  have hB : 2 + 1 / a ≤ (m : ℝ) * ε / 2 := by
    have : (2 + 1 / a) * 2 / ε ≤ m := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hC : 2 * (1 + κ) ≤ κ * a * m := by
    have : 2 * (1 + κ) / (κ * a) ≤ m := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm (m : ℝ)] at this
  refine (measure_mono (deviation_subset c hc0 hc1 hε hB)).trans ?_
  refine (hn1 _ hA).trans (ENNReal.ofReal_le_ofReal ?_)
  set n := ⌊(m : ℝ) * a⌋₊ with hn
  set N := ⌊(n : ℝ) / a⌋₊ with hN
  have hma0 : 0 ≤ (m : ℝ) * a := mul_nonneg (Nat.cast_nonneg m) hc0.le
  have hn_le : (n : ℝ) ≤ m * a := Nat.floor_le hma0
  have hn_gt : (m : ℝ) * a < n + 1 := Nat.lt_floor_add_one _
  have hNm : (N : ℝ) ≤ m := by
    have : (N : ℝ) * a ≤ m * a := (floor_mul_le hc0 n).trans hn_le
    exact le_of_mul_le_mul_right this hc0
  have hexp1 : exp (-(n * (ε / 2) ^ 2 * a / 4)) ≤ exp (κ - κ * a * m) := by
    rw [exp_le_exp]
    have : (n : ℝ) * (ε / 2) ^ 2 * a / 4 = n * κ := by rw [hκ]; ring
    rw [this]
    have hscaled := mul_lt_mul_of_pos_right hn_gt hκ0
    linarith only [hscaled]
  have hexp2 : 2 * exp (κ - κ * a * m) ≤ exp (-(κ * a / 2 * m)) := by
    have h2 : (2 : ℝ) ≤ exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc 2 * exp (κ - κ * a * m) ≤ exp 1 * exp (κ - κ * a * m) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (1 + (κ - κ * a * m)) := (exp_add _ _).symm
      _ ≤ exp (-(κ * a / 2 * m)) := by rw [exp_le_exp]; linarith
  calc ((N : ℝ) + 1) * exp (-(n * (ε / 2) ^ 2 * a / 4))
      ≤ (2 * m) * exp (κ - κ * a * m) :=
        mul_le_mul (by linarith) hexp1 (exp_pos _).le (by positivity)
    _ = m * (2 * exp (κ - κ * a * m)) := by ring
    _ ≤ m * exp (-(κ * a / 2 * m)) :=
        mul_le_mul_of_nonneg_left hexp2 (Nat.cast_nonneg m)

/-- HLMS Lemma 7.6, corrected, in the printed form `m (1 + C)^(-m)`, with `C > 0`
independent of `m`. -/
theorem measure_deviation_le {b : ℕ} (α : LetterDistribution b)
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      μ {x | (m : ℝ) * ε < |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} ≤
        ENNReal.ofReal (m * (1 + C) ^ (-(m : ℝ))) := by
  obtain ⟨C, hC, h⟩ := measure_deviation_le_exp α hμ c hc0 hc1 hε
  refine ⟨exp C - 1, by linarith [Real.add_one_lt_exp hC.ne'], ?_⟩
  filter_upwards [h] with m hm
  have : (1 + (exp C - 1)) ^ (-(m : ℝ)) = exp (-(C * m)) := by
    rw [add_sub_cancel, ← Real.exp_mul]
    ring_nf
  rwa [this]

/-! ### HLMS Theorem 7.7: the strong law of large numbers -/

theorem HasPrefixLaw.measure_univ {b : ℕ} {α : LetterDistribution b}
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) : μ Set.univ = 1 := by
  have h := hμ 0 (fun _ => True)
  rw [Set.ofPred_true, Finset.filter_true_of_mem (fun _ _ => trivial), α.sum_wordMass 0,
    ENNReal.ofReal_one] at h
  exact h

/-- The deviation probabilities of Lemma 7.6 have a finite sum. -/
theorem tsum_measure_deviation_ne_top {b : ℕ} (α : LetterDistribution b)
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∑' m : ℕ, μ {x | (m : ℝ) * ε < |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} ≠
      ⊤ := by
  obtain ⟨C, hC, h⟩ := measure_deviation_le_exp α hμ c hc0 hc1 hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  set f : ℕ → ℝ := fun m => m * exp (-(C * m)) + if m < M then 1 else 0 with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => by
    simp only [hf]
    have : (0 : ℝ) ≤ if m < M then 1 else 0 := by split_ifs <;> norm_num
    positivity
  have hsum : Summable f := by
    refine Summable.add ?_ ?_
    · have := Real.summable_pow_mul_exp_neg_nat_mul 1 hC
      refine this.congr fun m => ?_
      simp only [pow_one]
      ring_nf
    · refine summable_of_ne_finset_zero (s := Finset.range M) fun m hm => ?_
      simp only [Finset.mem_range, not_lt] at hm
      simp [not_lt.mpr hm]
  have hle : ∀ m : ℕ, μ {x | (m : ℝ) * ε <
      |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} ≤ ENNReal.ofReal (f m) := by
    intro m
    rcases le_or_gt M m with hm | hm
    · refine (hM m hm).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [hf, not_lt.mpr hm, ite_false, add_zero, le_refl]
    · refine (measure_mono (Set.subset_univ _)).trans ?_
      rw [hμ.measure_univ, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [hf, hm, ite_true]
      have : 0 ≤ (m : ℝ) * exp (-(C * m)) := by positivity
      linarith
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
  exact ENNReal.ofReal_ne_top

/-- HLMS Theorem 7.7 (strong law of large numbers): for a letter `c` with
`0 < α c < 1`, almost every sequence has letter frequency `α c`. -/
theorem ae_tendsto_count_div {b : ℕ} (α : LetterDistribution b)
    {μ : Measure (ℕ → Fin b)} (hμ : HasPrefixLaw α μ) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun m : ℕ => (count c (fun i : Fin m => x i) : ℝ) / m) atTop
      (𝓝 (α.prob c)) := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, x ∉ {x : ℕ → Fin b | (m : ℝ) *
      (1 / ((k : ℝ) + 1)) < |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} :=
    fun k => ae_eventually_notMem
      (tsum_measure_deviation_ne_top α hμ c hc0 hc1 (by positivity))
  filter_upwards [ae_all_iff.mpr hk] with x hx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hx k)
  refine ⟨max M 1, fun m hm => ?_⟩
  have hmM : M ≤ m := le_of_max_le_left hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have h := hM m hmM
  simp only [not_lt] at h
  rw [Real.dist_eq]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have : (count c (fun i : Fin m => x i) : ℝ) / m - α.prob c =
      ((count c (fun i : Fin m => x i) : ℝ) - m * α.prob c) / m := by
    field_simp
  rw [this, abs_div, abs_of_pos (by linarith : (0 : ℝ) < m), div_lt_iff₀ (by linarith)]
  calc |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|
      ≤ m * (1 / ((k : ℝ) + 1)) := h
    _ < δ * m := by rw [mul_comm]; exact mul_lt_mul_of_pos_right hk (by linarith)

end Agafonov.HLMSBinomialTail
