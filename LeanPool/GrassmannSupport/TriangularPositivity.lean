/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.GrassmannSupport.GaussianBinomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Lemma

/-!
# Positivity of the incidence certificate

Constructs the unique solution `tailWeight q n k d : ℕ → ℝ` to the `d × d` upper-triangular
linear system
`∑_{s ∈ [r, d)} C_{r, s} · w_s = 1` (`0 ≤ r < d`)
and proves strict positivity `0 < tailWeight q n k d r` for every `0 ≤ r < d` whenever
`2 ≤ q`, `2 * k ≤ n`, and `1 ≤ d < k`.

The positivity proof uses no division, `q`-factorials, or matrix inversion: from the Gaussian
absorption identity we derive an exact natural-number relation between adjacent rows `r` and
`r + 1`, yielding both step-1 diagonal dominance (`C_{r, r+1} < C_{r+1, r+1}`) and `2 × 2`
total positivity (`C_{r, s} · C_{r+1, r+1} ≤ C_{r, r+1} · C_{r+1, s}` for `s ≥ r + 2`), so
eliminating `w_{r+1}` between adjacent rows preserves strict positivity by backward induction.
-/

@[expose] public section

namespace GrassmannMinSupport

/-! ## Adjacent-Row Identity and `TP₂` Inequalities -/

/-- Exact natural-number relation between adjacent rows `r` and `r + 1` of `tailCount`. -/
private lemma tailCount_adjacent_eq {q n k d r s : ℕ}
    (hq : 2 ≤ q) (hn : 2 * k ≤ n) (hd : d < k) (hr : r + 1 < d)
    (hrs : r + 1 ≤ s) (hsm : s ≤ k - d + r) :
    q ^ (k - s) * (q ^ (s - r) - 1) * (q ^ (n - k - d + r + 1) - 1) * tailCount q n k d r s =
      (q ^ (k - r) - 1) * (q ^ (k - d + r + 1 - s) - 1) * tailCount q n k d (r + 1) s := by
  have hq1 : 1 ≤ q := by omega
  have hcond1 : r ≤ s ∧ s ≤ k - d + r := ⟨by omega, hsm⟩
  have hcond2 : r + 1 ≤ s ∧ s ≤ k - d + (r + 1) := ⟨hrs, by omega⟩
  simp only [tailCount, hcond1, hcond2, and_self, ↓reduceIte]
  have habs1 : (q ^ (s - r) - 1) * gaussBinom q (k - r) (s - r) =
      (q ^ (k - r) - 1) * gaussBinom q (k - (r + 1)) (s - (r + 1)) := by
    have h := gaussBinom_absorption hq1 (a := k - r) (b := s - r) (by omega) (by omega)
    have h1 : k - r - 1 = k - (r + 1) := by omega
    have h2 : s - r - 1 = s - (r + 1) := by omega
    rwa [h1, h2] at h
  have habs2 : (q ^ (k - d + r + 1 - s) - 1) *
        gaussBinom q (n - k - d + (r + 1)) (k - d + (r + 1) - s) =
      (q ^ (n - k - d + r + 1) - 1) * gaussBinom q (n - k - d + r) (k - d + r - s) := by
    have h := gaussBinom_absorption hq1 (a := n - k - d + r + 1) (b := k - d + r + 1 - s)
      (by omega) (by omega)
    have h1 : n - k - d + r + 1 - 1 = n - k - d + r := by omega
    have h2 : k - d + r + 1 - s - 1 = k - d + r - s := by omega
    have h3 : n - k - d + (r + 1) = n - k - d + r + 1 := by omega
    have h4 : k - d + (r + 1) - s = k - d + r + 1 - s := by omega
    rw [h3, h4]
    rwa [h1, h2] at h
  have hpow : q ^ ((k - s) * (k - d + (r + 1) - s)) =
      q ^ (k - s) * q ^ ((k - s) * (k - d + r - s)) := by
    have hexp : (k - s) * (k - d + (r + 1) - s) = (k - s) + (k - s) * (k - d + r - s) := by
      have hsub : k - d + (r + 1) - s = (k - d + r - s) + 1 := by omega
      rw [hsub]
      ring
    rw [hexp, pow_add]
  calc
    q ^ (k - s) * (q ^ (s - r) - 1) * (q ^ (n - k - d + r + 1) - 1) *
        (q ^ ((k - s) * (k - d + r - s)) * gaussBinom q (k - r) (s - r) *
          gaussBinom q (n - k - d + r) (k - d + r - s))
        = (q ^ (k - s) * q ^ ((k - s) * (k - d + r - s))) *
            ((q ^ (s - r) - 1) * gaussBinom q (k - r) (s - r)) *
            ((q ^ (n - k - d + r + 1) - 1) * gaussBinom q (n - k - d + r) (k - d + r - s)) := by
          ring
    _ = q ^ ((k - s) * (k - d + (r + 1) - s)) *
            ((q ^ (k - r) - 1) * gaussBinom q (k - (r + 1)) (s - (r + 1))) *
            ((q ^ (k - d + r + 1 - s) - 1) *
              gaussBinom q (n - k - d + (r + 1)) (k - d + (r + 1) - s)) := by
          rw [← hpow, habs1, ← habs2]
    _ = (q ^ (k - r) - 1) * (q ^ (k - d + r + 1 - s) - 1) *
          (q ^ ((k - s) * (k - d + (r + 1) - s)) *
            gaussBinom q (k - (r + 1)) (s - (r + 1)) *
            gaussBinom q (n - k - d + (r + 1)) (k - d + (r + 1) - s)) := by
          ring

/-- Step-1 diagonal dominance: `C_{r, r + 1} < C_{r + 1, r + 1}` for `2 ≤ q`, `2 * k ≤ n`,
`d < k`, and `r + 1 < d`. -/
private lemma tailCount_step1_lt {q n k d r : ℕ}
    (hq : 2 ≤ q) (hn : 2 * k ≤ n) (hd : d < k) (hr : r + 1 < d) :
    tailCount q n k d r (r + 1) < tailCount q n k d (r + 1) (r + 1) := by
  have h10 := tailCount_adjacent_eq hq hn hd hr le_rfl (by omega : r + 1 ≤ k - d + r)
  have hsub1 : r + 1 - r = 1 := by omega
  have hsub2 : k - d + r + 1 - (r + 1) = k - d := by omega
  rw [hsub1, pow_one, hsub2] at h10
  have hdiag : 0 < tailCount q n k d (r + 1) (r + 1) :=
    tailCount_diag_pos (by omega) hn (by omega)
  have hcoeff_lt :
      (q ^ (k - r) - 1) * (q ^ (k - d) - 1) <
        q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) := by
    have hpow_le : q ^ (k - d + 1) ≤ q ^ (n - k - d + r + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : q ^ (k - (r + 1)) * (q ^ (k - d + 1) - 1) ≤
        q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) := by
      have h1 : q ^ (k - (r + 1)) * 1 ≤ q ^ (k - (r + 1)) * (q - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_one] at h1
      exact Nat.mul_le_mul h1 (Nat.sub_le_sub_right hpow_le 1)
    have hstrict :
        (q ^ (k - r) - 1) * (q ^ (k - d) - 1) < q ^ (k - (r + 1)) * (q ^ (k - d + 1) - 1) := by
      have hkr : k - r = (k - (r + 1)) + 1 := by omega
      rw [hkr, pow_succ, pow_succ]
      have hA : 1 ≤ q ^ (k - (r + 1)) := Nat.one_le_pow _ _ (by omega)
      have hB : 2 ≤ q ^ (k - d) := by
        calc
          2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (k - d) := Nat.pow_le_pow_right (by omega) (by omega)
      have hAq : 1 ≤ q ^ (k - (r + 1)) * q := Nat.mul_pos hA (by omega)
      have hBq : 1 ≤ q ^ (k - d) * q := Nat.mul_pos (by omega) (by omega)
      zify [hAq, (by omega : 1 ≤ q ^ (k - d)), hBq]
      nlinarith
    exact lt_of_lt_of_le hstrict hstep
  have hmul :
      q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) *
        tailCount q n k d r (r + 1) <
      q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) *
        tailCount q n k d (r + 1) (r + 1) := by
    rw [h10]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt hdiag
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- `2 × 2` total positivity: `C_{r, s} · C_{r + 1, r + 1} ≤ C_{r, r + 1} · C_{r + 1, s}`
for all `s ≥ r + 2`. -/
private lemma tailCount_tp2_le {q n k d r s : ℕ}
    (hq : 2 ≤ q) (hn : 2 * k ≤ n) (hd : d < k) (hr : r + 1 < d) (hs : r + 2 ≤ s) :
    tailCount q n k d r s * tailCount q n k d (r + 1) (r + 1) ≤
      tailCount q n k d r (r + 1) * tailCount q n k d (r + 1) s := by
  by_cases hsm : s ≤ k - d + r
  · have h9 := tailCount_adjacent_eq hq hn hd hr (by omega : r + 1 ≤ s) hsm
    have h10 := tailCount_adjacent_eq hq hn hd hr le_rfl (by omega : r + 1 ≤ k - d + r)
    have hsub1 : r + 1 - r = 1 := by omega
    have hsub2 : k - d + r + 1 - (r + 1) = k - d := by omega
    rw [hsub1, pow_one, hsub2] at h10
    have hP_pos : 0 < q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) := by
      have h1 : 0 < q ^ (k - (r + 1)) := Nat.pow_pos (by omega)
      have h2 : 0 < q - 1 := by omega
      have h3 : 0 < q ^ (n - k - d + r + 1) - 1 := by
        have hp : 2 ≤ q ^ (n - k - d + r + 1) := by
          calc
            2 ≤ q := hq
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (n - k - d + r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hpow_comb : q ^ (s - r - 1) * q ^ (k - s) = q ^ (k - (r + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have h11 :
        (q ^ (s - r) - 1) * (q ^ (k - d) - 1) *
            (tailCount q n k d r s * tailCount q n k d (r + 1) (r + 1)) =
          q ^ (s - r - 1) * (q - 1) * (q ^ (k - d + r + 1 - s) - 1) *
            (tailCount q n k d r (r + 1) * tailCount q n k d (r + 1) s) := by
      apply Nat.eq_of_mul_eq_mul_left hP_pos
      calc
        q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) *
            ((q ^ (s - r) - 1) * (q ^ (k - d) - 1) *
              (tailCount q n k d r s * tailCount q n k d (r + 1) (r + 1)))
            = q ^ (s - r - 1) * (q - 1) * (q ^ (k - d) - 1) *
                tailCount q n k d (r + 1) (r + 1) *
                (q ^ (k - s) * (q ^ (s - r) - 1) * (q ^ (n - k - d + r + 1) - 1) *
                  tailCount q n k d r s) := by
              rw [← hpow_comb]
              ring
        _ = q ^ (s - r - 1) * (q - 1) * (q ^ (k - d) - 1) *
                tailCount q n k d (r + 1) (r + 1) *
                ((q ^ (k - r) - 1) * (q ^ (k - d + r + 1 - s) - 1) *
                  tailCount q n k d (r + 1) s) := by
              rw [h9]
        _ = q ^ (s - r - 1) * (q - 1) * (q ^ (k - d + r + 1 - s) - 1) *
                tailCount q n k d (r + 1) s *
                ((q ^ (k - r) - 1) * (q ^ (k - d) - 1) *
                  tailCount q n k d (r + 1) (r + 1)) := by
              ring
        _ = q ^ (s - r - 1) * (q - 1) * (q ^ (k - d + r + 1 - s) - 1) *
                tailCount q n k d (r + 1) s *
                (q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) *
                  tailCount q n k d r (r + 1)) := by
              rw [← h10]
        _ = q ^ (k - (r + 1)) * (q - 1) * (q ^ (n - k - d + r + 1) - 1) *
              (q ^ (s - r - 1) * (q - 1) * (q ^ (k - d + r + 1 - s) - 1) *
                (tailCount q n k d r (r + 1) * tailCount q n k d (r + 1) s)) := by
              ring
    have hA_pos : 0 < (q ^ (s - r) - 1) * (q ^ (k - d) - 1) := by
      have h1 : 2 ≤ q ^ (s - r) := by
        calc
          2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (s - r) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ≤ q ^ (k - d) := by
        calc
          2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (k - d) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hB_le_A :
        q ^ (s - r - 1) * (q - 1) * (q ^ (k - d + r + 1 - s) - 1) ≤
          (q ^ (s - r) - 1) * (q ^ (k - d) - 1) := by
      have h1 : q ^ (s - r - 1) * (q - 1) ≤ q ^ (s - r) - 1 := by
        have hsr : s - r = (s - r - 1) + 1 := by omega
        rw [hsr, pow_succ, Nat.mul_sub_left_distrib, mul_one]
        have hge : 1 ≤ q ^ (s - r - 1) := Nat.one_le_pow _ _ (by omega)
        exact Nat.sub_le_sub_left hge _
      have h2 : q ^ (k - d + r + 1 - s) - 1 ≤ q ^ (k - d) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      exact Nat.mul_le_mul h1 h2
    have hmul :
        (q ^ (s - r) - 1) * (q ^ (k - d) - 1) *
            (tailCount q n k d r s * tailCount q n k d (r + 1) (r + 1)) ≤
          (q ^ (s - r) - 1) * (q ^ (k - d) - 1) *
            (tailCount q n k d r (r + 1) * tailCount q n k d (r + 1) s) := by
      rw [h11]
      exact Nat.mul_le_mul_right _ hB_le_A
    exact Nat.le_of_mul_le_mul_left hmul hA_pos
  · have hzero : tailCount q n k d r s = 0 := by
      simp [tailCount, hsm]
    rw [hzero, zero_mul]
    exact Nat.zero_le _

/-! ## Back-Substitution and Positivity of the Triangular System -/

/-- `tailWeightStep q n k d t` builds the solution for indices `r ∈ [d - t, d)` by
back-substitution from `r = d - 1` down to `r = d - t`. -/
noncomputable def tailWeightStep (q n k d : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ => 0
  | t + 1 =>
    let prev := tailWeightStep q n k d t
    let r := d - 1 - t
    let val :=
      (1 - ∑ s ∈ Finset.Ico (r + 1) d, (tailCount q n k d r s : ℝ) * prev s) /
        (tailCount q n k d r r : ℝ)
    Function.update prev r val

private lemma sum_Ico_succ_bot {a b : ℕ} (h : a < b) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Ico a b, f s = f a + ∑ s ∈ Finset.Ico (a + 1) b, f s := by
  have heq : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : a ∉ Finset.Ico (a + 1) b := by
    simp only [Finset.mem_Ico]
    omega
  rw [heq, Finset.sum_insert hnotmem]

/-- The unique solution `w : ℕ → ℝ` to the upper-triangular incidence system
`∑_{s ∈ [r, d)} C_{r, s} · w_s = 1` (`0 ≤ r < d`). -/
noncomputable def tailWeight (q n k d : ℕ) : ℕ → ℝ :=
  tailWeightStep q n k d d

private lemma tailWeightStep_succ_of_gt {q n k d t s : ℕ} (hs : d - 1 - t < s) :
    tailWeightStep q n k d (t + 1) s = tailWeightStep q n k d t s := by
  simp only [tailWeightStep]
  exact Function.update_of_ne (by omega) _ _

private lemma tailWeightStep_sum_eq_one {q n k d : ℕ}
    (hq : 1 ≤ q) (hn : 2 * k ≤ n) (hd : d ≤ k) :
    ∀ t ≤ d, ∀ r, d - t ≤ r → r < d →
      ∑ s ∈ Finset.Ico r d, (tailCount q n k d r s : ℝ) * tailWeightStep q n k d t s = 1 := by
  intro t
  induction t with
  | zero =>
    intro _ r hr1 hr2
    omega
  | succ t ih =>
    intro ht r hr1 hr2
    by_cases hreq : r = d - 1 - t
    · subst hreq
      have hsplit :
          ∑ s ∈ Finset.Ico (d - 1 - t) d,
              (tailCount q n k d (d - 1 - t) s : ℝ) * tailWeightStep q n k d (t + 1) s =
            (tailCount q n k d (d - 1 - t) (d - 1 - t) : ℝ) *
              tailWeightStep q n k d (t + 1) (d - 1 - t) +
            ∑ s ∈ Finset.Ico (d - 1 - t + 1) d,
              (tailCount q n k d (d - 1 - t) s : ℝ) * tailWeightStep q n k d (t + 1) s :=
        sum_Ico_succ_bot hr2 _
      rw [hsplit]
      have htail :
          ∑ s ∈ Finset.Ico (d - 1 - t + 1) d,
              (tailCount q n k d (d - 1 - t) s : ℝ) * tailWeightStep q n k d (t + 1) s =
            ∑ s ∈ Finset.Ico (d - 1 - t + 1) d,
              (tailCount q n k d (d - 1 - t) s : ℝ) * tailWeightStep q n k d t s := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [tailWeightStep_succ_of_gt (by have := (Finset.mem_Ico.mp hs).1; omega)]
      rw [htail]
      have hself :
          tailWeightStep q n k d (t + 1) (d - 1 - t) =
            (1 - ∑ s ∈ Finset.Ico (d - 1 - t + 1) d,
              (tailCount q n k d (d - 1 - t) s : ℝ) * tailWeightStep q n k d t s) /
              (tailCount q n k d (d - 1 - t) (d - 1 - t) : ℝ) := by
        simp only [tailWeightStep, Function.update_self]
      rw [hself]
      have hdiag : (tailCount q n k d (d - 1 - t) (d - 1 - t) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (tailCount_diag_pos hq hn hd))
      field_simp [hdiag]
      ring
    · have hgt : d - 1 - t < r := by omega
      have hcongr :
          ∑ s ∈ Finset.Ico r d, (tailCount q n k d r s : ℝ) * tailWeightStep q n k d (t + 1) s =
            ∑ s ∈ Finset.Ico r d, (tailCount q n k d r s : ℝ) * tailWeightStep q n k d t s := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [tailWeightStep_succ_of_gt (by have := (Finset.mem_Ico.mp hs).1; omega)]
      rw [hcongr]
      exact ih (by omega) r (by omega) hr2

private lemma tailWeightStep_pos {q n k d : ℕ}
    (hq : 2 ≤ q) (hn : 2 * k ≤ n) (hd : d < k) :
    ∀ t ≤ d, ∀ r, d - t ≤ r → r < d →
      0 < tailWeightStep q n k d t r := by
  intro t
  induction t with
  | zero =>
    intro _ r hr1 hr2
    omega
  | succ t ih =>
    intro ht r hr1 hr2
    by_cases hreq : r = d - 1 - t
    · subst hreq
      set r₀ := d - 1 - t
      by_cases ht0 : t = 0
      · subst ht0
        have hr0 : r₀ + 1 = d := by omega
        have hself :
            tailWeightStep q n k d 1 r₀ =
              (1 - ∑ s ∈ Finset.Ico (r₀ + 1) d,
                (tailCount q n k d r₀ s : ℝ) * tailWeightStep q n k d 0 s) /
                (tailCount q n k d r₀ r₀ : ℝ) := by
          simp only [tailWeightStep, Function.update_self, r₀]
        rw [hself, hr0, Finset.Ico_self, Finset.sum_empty, sub_zero]
        have hdiag : (0 : ℝ) < (tailCount q n k d r₀ r₀ : ℝ) :=
          Nat.cast_pos.mpr (tailCount_diag_pos (by omega) hn (by omega))
        exact div_pos zero_lt_one hdiag
      · have hr1_lt : r₀ + 1 < d := by omega
        let w := tailWeightStep q n k d (t + 1)
        have hrow_r :
            ∑ s ∈ Finset.Ico r₀ d, (tailCount q n k d r₀ s : ℝ) * w s = 1 :=
          tailWeightStep_sum_eq_one (by omega) hn (by omega) (t + 1) ht r₀ (by omega) hr2
        have hrow_r1 :
            ∑ s ∈ Finset.Ico (r₀ + 1) d, (tailCount q n k d (r₀ + 1) s : ℝ) * w s = 1 :=
          tailWeightStep_sum_eq_one (by omega) hn (by omega) (t + 1) ht (r₀ + 1) (by omega) hr1_lt
        have hsplit_r :
            ∑ s ∈ Finset.Ico r₀ d, (tailCount q n k d r₀ s : ℝ) * w s =
              (tailCount q n k d r₀ r₀ : ℝ) * w r₀ +
                (tailCount q n k d r₀ (r₀ + 1) : ℝ) * w (r₀ + 1) +
                ∑ s ∈ Finset.Ico (r₀ + 2) d, (tailCount q n k d r₀ s : ℝ) * w s := by
          rw [sum_Ico_succ_bot hr2, sum_Ico_succ_bot hr1_lt]
          ring
        have hsplit_r1 :
            ∑ s ∈ Finset.Ico (r₀ + 1) d, (tailCount q n k d (r₀ + 1) s : ℝ) * w s =
              (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) * w (r₀ + 1) +
                ∑ s ∈ Finset.Ico (r₀ + 2) d, (tailCount q n k d (r₀ + 1) s : ℝ) * w s :=
          sum_Ico_succ_bot hr1_lt _
        rw [hsplit_r] at hrow_r
        rw [hsplit_r1] at hrow_r1
        have helim :
            (tailCount q n k d r₀ r₀ : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) * w r₀ =
              ((tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) - (tailCount q n k d r₀ (r₀ + 1) : ℝ)) +
              ∑ s ∈ Finset.Ico (r₀ + 2) d,
                ((tailCount q n k d r₀ (r₀ + 1) : ℝ) * (tailCount q n k d (r₀ + 1) s : ℝ) -
                  (tailCount q n k d r₀ s : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ)) *
                  w s := by
          have hsum_eq :
              ∑ s ∈ Finset.Ico (r₀ + 2) d,
                ((tailCount q n k d r₀ (r₀ + 1) : ℝ) * (tailCount q n k d (r₀ + 1) s : ℝ) -
                  (tailCount q n k d r₀ s : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ)) *
                  w s =
              (tailCount q n k d r₀ (r₀ + 1) : ℝ) *
                (∑ s ∈ Finset.Ico (r₀ + 2) d, (tailCount q n k d (r₀ + 1) s : ℝ) * w s) -
              (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) *
                (∑ s ∈ Finset.Ico (r₀ + 2) d, (tailCount q n k d r₀ s : ℝ) * w s) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro s _
            ring
          rw [hsum_eq]
          have h1 := congrArg (fun x => (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) * x) hrow_r
          have h2 := congrArg (fun x => (tailCount q n k d r₀ (r₀ + 1) : ℝ) * x) hrow_r1
          linarith
        have hstep1 :
            (0 : ℝ) < (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) -
              (tailCount q n k d r₀ (r₀ + 1) : ℝ) := by
          have hlt : (tailCount q n k d r₀ (r₀ + 1) : ℝ) <
              (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) :=
            Nat.cast_lt.mpr (tailCount_step1_lt hq hn hd hr1_lt)
          linarith
        have hsum_nonneg :
            (0 : ℝ) ≤ ∑ s ∈ Finset.Ico (r₀ + 2) d,
              ((tailCount q n k d r₀ (r₀ + 1) : ℝ) * (tailCount q n k d (r₀ + 1) s : ℝ) -
                (tailCount q n k d r₀ s : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ)) *
                w s := by
          apply Finset.sum_nonneg
          intro s hs
          have hs_ge : r₀ + 2 ≤ s := (Finset.mem_Ico.mp hs).1
          have hs_lt : s < d := (Finset.mem_Ico.mp hs).2
          have htp2 :
              (tailCount q n k d r₀ s : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) ≤
                (tailCount q n k d r₀ (r₀ + 1) : ℝ) * (tailCount q n k d (r₀ + 1) s : ℝ) := by
            exact_mod_cast tailCount_tp2_le hq hn hd hr1_lt hs_ge
          have hws : 0 < w s := by
            change 0 < tailWeightStep q n k d (t + 1) s
            rw [tailWeightStep_succ_of_gt (by omega)]
            exact ih (by omega) s (by omega) hs_lt
          exact mul_nonneg (by linarith) (le_of_lt hws)
        have hprod_pos :
            0 < (tailCount q n k d r₀ r₀ : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) :=
          mul_pos
            (Nat.cast_pos.mpr (tailCount_diag_pos (by omega) hn (by omega)))
            (Nat.cast_pos.mpr (tailCount_diag_pos (by omega) hn (by omega)))
        have hlhs_pos :
            0 < (tailCount q n k d r₀ r₀ : ℝ) * (tailCount q n k d (r₀ + 1) (r₀ + 1) : ℝ) * w r₀ :=
          by linarith
        exact pos_of_mul_pos_right hlhs_pos (le_of_lt hprod_pos)
    · rw [tailWeightStep_succ_of_gt (by omega)]
      exact ih (by omega) r (by omega) hr2

/-- The back-substitution weights `tailWeight q n k d` solve the upper-triangular incidence
system `∑_{s ∈ [r, d)} C_{r, s} · w_s = 1` for every `0 ≤ r < d`. -/
theorem tailWeight_sum_eq_one {q n k d r : ℕ}
    (hq : 1 ≤ q) (hn : 2 * k ≤ n) (hd : d ≤ k) (hr : r < d) :
    ∑ s ∈ Finset.Ico r d, (tailCount q n k d r s : ℝ) * tailWeight q n k d s = 1 :=
  tailWeightStep_sum_eq_one hq hn hd d le_rfl r (by omega) hr

/-- Every weight `tailWeight q n k d r` (`0 ≤ r < d`) is strictly positive whenever `2 ≤ q`,
`2 * k ≤ n`, and `d < k`. -/
theorem tailWeight_pos {q n k d r : ℕ}
    (hq : 2 ≤ q) (hn : 2 * k ≤ n) (hd : d < k) (hr : r < d) :
    0 < tailWeight q n k d r :=
  tailWeightStep_pos hq hn hd d le_rfl r (by omega) hr

end GrassmannMinSupport
