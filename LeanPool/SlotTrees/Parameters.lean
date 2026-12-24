/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Counting
public import LeanPool.SlotTrees.Finite

/-!
# Choosing the parameters

Choosing the height as a function of n avoids a subsequence argument.
Given t ≥ 2 with 10t² ≤ √(log log n), take j = floor((2F(n)-3)/t).
Then h = jt+1 and q = j(t-1). The slack of three units makes the
rounding in the size budget harmless.
-/

@[expose] public section

namespace SlotTree
open Real
noncomputable section

theorem large_F {n : ℕ} (h : 0 < log n) (d : 0 < log (log n)) :
    √(log (log n)) ≤ 2 * F n := by
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr h)
  rw [log_sqrt h.le] at hh
  have g : log (log n) ≤ 2 * √(log n) := by linarith
  have u := (sq_le_sq₀ d.le (by positivity)).mpr g
  have hu : log (log n) / 4 ≤ log n / log (log n) := by
    apply (le_div_iff₀ d).mpr
    nlinarith only [u, sq_sqrt h.le]
  have hv := Real.sqrt_le_sqrt hu
  have sqrt_four : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [Real.sqrt_div d.le, sqrt_four] at hv
  unfold F
  linarith

theorem affordable_factor {n t j q c : ℕ} (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n)))
    (e : j + q = j * t) (B : c ≤ 1 + t * (j * t + 1)) (high : (j : ℝ) * t + 3 ≤ 2 * F n) :
    c * (slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) + 1) ≤ n := by
  have T : (2 : ℝ) ≤ t := by exact_mod_cast ht
  apply size_budget_factor hn hd B
  · have := Nat.mul_le_mul_left t (show q ≤ j * t + 1 by omega)
    omega
  · push_cast
    have hb : 1 + (t : ℝ) * (j * t + 1) ≤ 2 * t * F n := by
      nlinarith only [T, mul_le_mul_of_nonneg_left high (Nat.cast_nonneg t)]
    have hs : 2 * (t : ℝ) ≤ √(log (log n)) := by nlinarith only [T, small]
    have hu := mul_le_mul_of_nonneg_right hs (show 0 ≤ F n from sqrt_nonneg _)
    apply le_trans ((sq_le_sq₀ (by positivity) (by unfold F; positivity)).mpr (hb.trans hu))
    rw [mul_pow, sq_sqrt hd.le, F, sq_sqrt (by positivity), mul_div_cancel₀ _ hd.ne']
  · push_cast
    linarith

theorem affordable {n t j q : ℕ} (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n)))
    (e : j + q = j * t) (hj : 0 < j) (high : (j : ℝ) * t + 3 ≤ 2 * F n) :
    6 * (slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) + 1) ≤ n := by
  apply affordable_factor hn hd ht small e _ high
  have hjt := Nat.le_mul_of_pos_left t hj
  have := Nat.mul_le_mul ht (show 3 ≤ j * t + 1 by omega)
  omega

theorem normalized_bound {t j k r n u : ℕ} (ht : 2 ≤ t)
    (big : 10 * (t : ℝ) ^ 2 ≤ 2 * F n) (high : (j : ℝ) * t + 3 ≤ 2 * F n)
    (low : 2 * F n < (j + 1 : ℝ) * t + 3)
    (size : 3 * k + r = n) (hr : r ≤ 5)
    (u₁ : 8 * u + j ≤ j * t) (u₂ : j * t < 8 * (u + 1) + j) :
    |(((k + u : ℕ) : ℝ) - (n : ℝ) / 3) / F n - 1 / 4| ≤ 1 / (t : ℝ) := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0 : ℝ) < t := by linarith
  have fp : 0 < F n := by nlinarith only [big, ht']
  have hn : (n : ℝ) = 3 * k + r := by exact_mod_cast size.symm
  have R : (r : ℝ) ≤ 5 := by exact_mod_cast hr
  have U : (8 : ℝ) * u + j ≤ j * t := by exact_mod_cast u₁
  have V : (j : ℝ) * t ≤ 8 * (u + 1) + j := by exact_mod_cast u₂.le
  rw [Nat.cast_add]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ fp]
    apply (mul_le_mul_iff_right₀ tp).mp
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right low.le tp.le,
      mul_le_mul_of_nonneg_right V tp.le, high, big, ht',
      mul_le_mul_of_nonneg_right R tp.le, congrArg (fun x => x * (t : ℝ)) hn]
  · have weak : ((k : ℝ) + u - n / 3) / F n ≤ 1 / 4 := by
      rw [div_le_iff₀ fp]
      linarith only [hn, U, high, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) j]
    have : (0 : ℝ) ≤ 1 / t := by positivity
    linarith

/-- Target after interpolation: reserve 3, 4 or 5 items and take
    the integer part of one eighth of the tree deficiency. -/
def binCountFor (n t : ℕ) : ℕ :=
  let j := ⌊(2 * F n - 3) / t⌋₊
  let q := j * (t - 1)
  (n - 3) / 3 + q / 8

/-- The same rounded height is used with and without completion. -/
theorem height_parameters (n t : ℕ) (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n))) :
    let j := ⌊(2 * F n - 3) / t⌋₊
    let q := j * (t - 1)
    (j : ℝ) * t + 3 ≤ 2 * F n ∧ 2 * F n < (j + 1 : ℝ) * t + 3 ∧
    17 < j ∧ j + q = j * t ∧ 17 < q := by
  have T : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0 : ℝ) < t := by linarith
  have big := small.trans (large_F hn hd)
  let j := ⌊(2 * F n - 3) / t⌋₊
  have high : (j : ℝ) * t + 3 ≤ 2 * F n := by
    have := (le_div_iff₀ tp).mp
      (show (j : ℝ) ≤ (2 * F n - 3) / t from Nat.floor_le
        (div_nonneg (by nlinarith only [big, T]) tp.le))
    linarith
  have low : 2 * F n < (j + 1 : ℝ) * t + 3 := by
    have g : (2 * F n - 3) / t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ tp).mp g]
  have large : 17 < j := by
    by_contra! h
    have smallj : (j : ℝ) ≤ 17 := by exact_mod_cast h
    nlinarith only [low, big, T, mul_le_mul_of_nonneg_right smallj tp.le]
  let q := j * (t - 1)
  have twice : j * 2 ≤ j * t := Nat.mul_le_mul_left j ht
  have eq : j + q = j * t := by
    unfold q
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hq : 17 < q := by omega
  exact ⟨high, low, large, eq, hq⟩

/-- Nonasymptotic bound for the specified optimum, for all residues modulo 3. -/
theorem estimate_at (n t : ℕ) (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n))) :
    RealizesAt n (binCountFor n t) (denominator n ((n - 3) / 3)) ∧
      |((binCountFor n t : ℝ) - (n : ℝ) / 3) / F n - 1 / 4| ≤ 1 / (t : ℝ) := by
  let j := ⌊(2 * F n - 3) / t⌋₊
  let q := j * (t - 1)
  have big := small.trans (large_F hn hd)
  have bounds : (j : ℝ) * t + 3 ≤ 2 * F n ∧ 2 * F n < (j + 1 : ℝ) * t + 3 ∧
      17 < j ∧ j + q = j * t ∧ 17 < q := height_parameters n t hn hd ht small
  obtain ⟨high, low, large, eq, hq⟩ := bounds
  have cost := affordable hn hd ht small eq (by omega) high
  let k := (n - 3) / 3
  let r := (n - 3)%3 + 3
  let u := q / 8
  have hsize : 3 * k + r = n := by unfold k r; omega
  have fit : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t := by
    have := Nat.le_mul_of_pos_right k (by omega : 0 < t)
    unfold k at *
    omega
  refine ⟨?_, normalized_bound (u := u) ht big high low hsize (by unfold r; omega)
    (by unfold u; omega) (by unfold u; omega)⟩
  change RealizesAt n (k + u) (denominator n k)
  have cert := finite_at (k := k) (t := t) (b := k + u - 1) (r := r)
    (by omega) (by omega : 0 < q) eq fit (by unfold r; omega)
    (by unfold r u; omega) (by unfold u; omega)
  rwa [hsize, Nat.sub_add_cancel (by unfold u; omega : 1 ≤ k + u)] at cert

theorem estimate_explicit (n t : ℕ) (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n))) :
    Realizes n (binCountFor n t) ∧
      |((binCountFor n t : ℝ) - (n : ℝ) / 3) / F n - 1 / 4| ≤ 1 / (t : ℝ) :=
  (estimate_at n t hn hd ht small).imp_left RealizesAt.forget

/-- Existential version of the finite estimate. -/
theorem estimate (n t : ℕ) (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n))) :
    ∃ b, Realizes n b ∧ |((b : ℝ) - (n : ℝ) / 3) / F n - 1 / 4| ≤ 1 / (t : ℝ) :=
  ⟨binCountFor n t, estimate_explicit n t hn hd ht small⟩

end
end SlotTree
