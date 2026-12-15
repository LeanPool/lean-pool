/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Interval

/-!
# Regular records of the aperture parameter

After a running maximum, choose an index that maximizes the parameter divided by
the quarter power of the length. The normalized parameter decays to zero, so a
finite interval contains a maximizer. The resulting records can be chosen in
increasing order with parameters tending to infinity.
-/

public section

namespace FPPLattice

open Filter Set
open scoped Topology

private theorem aperture_record_ratio_eventually_lt (a : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (ha : ∀ s, 1 ≤ s → a s ≤ C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s : ℕ in atTop, a s / (s : ℝ) ^ ((1 : ℝ) / 4) < b := by
  have ht : Tendsto (fun s : ℕ => (72 * C) * (s : ℝ) ^ (-((1 : ℝ) / 24))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_mul (72 * C)
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually (gt_mem_nhds hb)] with s hs hsmall
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have hu : 0 < 2 + (s : ℝ) := by positivity
  have hlog : Real.log (2 + s) ≤ 24 * (2 + (s : ℝ)) ^ ((1 : ℝ) / 24) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 24))
    rw [Real.log_rpow hu] at h
    linarith only [h]
  have hpow : (2 + (s : ℝ)) ^ ((1 : ℝ) / 24) ≤ 3 * (s : ℝ) ^ ((1 : ℝ) / 24) := by
    calc
      _ ≤ (3 * (s : ℝ)) ^ ((1 : ℝ) / 24) :=
        Real.rpow_le_rpow hu.le (by linarith) (by norm_num)
      _ = (3 : ℝ) ^ ((1 : ℝ) / 24) * (s : ℝ) ^ ((1 : ℝ) / 24) :=
        Real.mul_rpow (by norm_num) hs0.le
      _ ≤ _ := by
        have h : (3 : ℝ) ^ ((1 : ℝ) / 24) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h
        exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs0.le _)
  have heq : (s : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((1 : ℝ) / 24) /
      (s : ℝ) ^ ((1 : ℝ) / 4) = (s : ℝ) ^ (-((1 : ℝ) / 24)) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_sub hs0]
    norm_num
  calc
    _ ≤ (C * (s : ℝ) ^ ((1 : ℝ) / 6) * (72 * (s : ℝ) ^ ((1 : ℝ) / 24))) /
        (s : ℝ) ^ ((1 : ℝ) / 4) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs0.le _)
      refine (ha s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith only [hlog, hpow]
    _ = _ := by
      rw [← heq]
      ring
    _ < b := hsmall

private theorem aperture_exists_record_after (a : ℕ → ℝ) (C : ℝ)
    (ha1 : ∀ s, 1 ≤ s → 1 ≤ a s)
    (ha : ∀ s, 1 ≤ s → a s ≤ C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s))
    (hunb : ¬ BddAbove (a '' {s | 1 ≤ s})) (k : ℕ) (b : ℝ) :
    ∃ n : ℕ, k < n ∧ b ≤ a n ∧
      ∀ s, 1 ≤ s → a s ≤ a n * max 1 (((s : ℝ) / n) ^ ((1 : ℝ) / 4)) := by
  have hC : 0 ≤ C := by
    have h := (ha1 1 le_rfl).trans (ha 1 le_rfl)
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    norm_num at h
    exact nonneg_of_mul_nonneg_left (zero_le_one.trans h) hlog
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc 0 k) a
    ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, hjb⟩ := not_bddAbove_iff.mp hunb (max b (a i))
  have hk (s : ℕ) (hs : s ≤ k) : a s < a j :=
    (hmax s (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩)).trans_lt
      ((le_max_right b (a i)).trans_lt hjb)
  obtain ⟨L, hL, hLmax⟩ := Finset.exists_max_image (Finset.Icc 1 j) a
    ⟨j, Finset.mem_Icc.mpr ⟨hj, le_rfl⟩⟩
  have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
  have hLj : L ≤ j := (Finset.mem_Icc.mp hL).2
  have hjL : a j ≤ a L := hLmax j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
  have hkL : k < L := lt_of_not_ge fun h => (hk L h).not_ge hjL
  let r (s : ℕ) := a s / (s : ℝ) ^ ((1 : ℝ) / 4)
  have hpos (s : ℕ) (hs : 1 ≤ s) : 0 < (s : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hrL : 0 < r L := div_pos (zero_lt_one.trans_le (ha1 L hL1)) (hpos L hL1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (aperture_record_ratio_eventually_lt a C hC ha hrL)
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Finset.Icc L (max L N)) r
    ⟨L, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  have hLn : L ≤ n := (Finset.mem_Icc.mp hn).1
  have hn1 := hL1.trans hLn
  have hrLn : r L ≤ r n := hnmax L (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  have hrn (s : ℕ) (hLs : L ≤ s) : r s ≤ r n := by
    by_cases h : s ≤ max L N
    · exact hnmax s (Finset.mem_Icc.mpr ⟨hLs, h⟩)
    · exact (hN s ((le_max_right L N).trans (le_of_not_ge h))).le.trans hrLn
  have hrbound (s : ℕ) (hs : 1 ≤ s) (h : r s ≤ r n) :
      a s ≤ a n * (((s : ℝ) / n) ^ ((1 : ℝ) / 4)) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_div_assoc]
    exact (div_le_iff₀ (hpos s hs)).mp h |>.trans_eq (by
      dsimp [r]
      rw [div_mul_eq_mul_div])
  have haLn : a L ≤ a n := by
    refine (hrbound L hL1 hrLn).trans ?_
    have hquot : (L : ℝ) / n ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast hLn)
    have hp : ((L : ℝ) / n) ^ ((1 : ℝ) / 4) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by positivity) hquot (by norm_num : (0 : ℝ) ≤ 1 / 4)
    exact mul_le_of_le_one_right (zero_le_one.trans (ha1 n hn1)) hp
  refine ⟨n, hkL.trans_le hLn, (le_max_left b (a i)).trans (hjb.le.trans (hjL.trans haLn)), ?_⟩
  intro s hs
  by_cases hLs : L ≤ s
  · exact (hrbound s hs (hrn s hLs)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans (ha1 n hn1)))
  · have hsL : s ≤ L := le_of_not_ge hLs
    exact (hLmax s (Finset.mem_Icc.mpr ⟨hs, hsL.trans hLj⟩)).trans
      (haLn.trans (le_mul_of_one_le_right (zero_le_one.trans (ha1 n hn1)) (le_max_left _ _)))

/-- **Records** (aperture.tex eq. `reg` l.323–327): an unbounded function with
`a(s) ≤ C s^{1/6} log(2+s)` has arbitrarily large records `n` with `a(n) → ∞` and
`a(s) ≤ a(n) max(1, (s/n)^{1/4})` for every `s ≥ 1`. -/
theorem exists_records (a : ℕ → ℝ) (C : ℝ) (ha1 : ∀ s, 1 ≤ s → 1 ≤ a s)
    (ha : ∀ s, 1 ≤ s → a s ≤ C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s))
    (hunb : ¬ BddAbove (a '' {s | 1 ≤ s})) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j, 1 ≤ n j) ∧ Tendsto (fun j => a (n j)) atTop atTop ∧
      ∀ j s, 1 ≤ s → a s ≤ a (n j) * max 1 (((s : ℝ) / n j) ^ ((1 : ℝ) / 4)) := by
  have hstep (j k : ℕ) : ∃ n : ℕ, k < n ∧ (j : ℝ) ≤ a n ∧
      ∀ s, 1 ≤ s → a s ≤ a n * max 1 (((s : ℝ) / n) ^ ((1 : ℝ) / 4)) :=
    aperture_exists_record_after a C ha1 ha hunb k j
  choose next hnext using hstep
  let n : ℕ → ℕ := Nat.rec (next 0 0) (fun j previous => next (j + 1) previous)
  have hspec (j : ℕ) : 1 ≤ n j ∧ (j : ℝ) ≤ a (n j) ∧
      ∀ s, 1 ≤ s → a s ≤ a (n j) * max 1 (((s : ℝ) / Nat.cast (n j)) ^ ((1 : ℝ) / 4)) := by
    cases j with
    | zero => exact ⟨Nat.succ_le_of_lt (hnext 0 0).1, (hnext 0 0).2⟩
    | succ j =>
        exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hnext (j + 1) (n j)).1),
          (hnext (j + 1) (n j)).2⟩
  exact ⟨n, strictMono_nat_of_lt_succ fun j => (hnext (j + 1) (n j)).1,
    fun j => (hspec j).1, tendsto_atTop_mono (fun j => (hspec j).2.1) tendsto_natCast_atTop_atTop,
    fun j => (hspec j).2.2⟩

end FPPLattice
