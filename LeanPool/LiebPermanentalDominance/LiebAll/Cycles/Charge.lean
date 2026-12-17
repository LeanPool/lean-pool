/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Schedule
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp

/-! # Charging a group of cycle counts to one exponential

Removing the constant term from each exponential costs a factor of
`b/a` in general. Once the point where the two bounds
cross is far enough from zero, a factor of `101/100` suffices.
The second argument uses the increasing secant slopes of
`y ↦ y^(b/a)` between one and the crossover.
-/

public section

namespace LiebAll.Cycles

open Real Finset

theorem charge_ratio {a b x d P : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hbase : a * x ≤ P) (hline : b * x - d ≤ P) :
    exp (-d) * (exp (b*x)-1) ≤ b/a * (exp P-1) := by
  have hb := ha.trans_le hab
  have hb' := mul_nonneg hb.le hx
  have h := convexOn_exp.2 (Set.mem_univ (-(b*x))) (Set.mem_univ 0)
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr ((div_le_one hb).mpr hab))
    (by ring : a/b + (1-a/b) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show a/b * -(b*x) = -(a*x) by field_simp] at h
  have hr : 1 - exp (-(b*x)) ≤ b/a * (1-exp (-P)) := by
    have h' := exp_le_exp.mpr (neg_le_neg hbase)
    apply le_of_mul_le_mul_left _ (div_pos ha hb)
    rw [← mul_assoc, div_mul_div_cancel₀ hb.ne', div_self ha.ne', one_mul]
    linarith only [h,h']
  calc
    _ = exp (b*x-d) * (1-exp (-(b*x))) := by
      rw [sub_eq_add_neg (b*x), exp_add, exp_neg (b*x)]
      field_simp
    _ ≤ exp P * (b/a * (1-exp (-P))) :=
      mul_le_mul (exp_le_exp.mpr hline) hr
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hb'))) (exp_pos _).le
    _ = _ := by rw [exp_neg]; field_simp

private theorem charge_large {b x d P : ℝ} (hline : b * x - d ≤ P)
    (hP : 101 ≤ exp P) :
    exp (-d) * (exp (b*x)-1) ≤ 101/100 * (exp P - 1) := by
  have h := exp_le_exp.mpr hline
  rw [sub_eq_add_neg, exp_add] at h
  linarith only [h, hP, exp_pos (-d)]

theorem charge_crossover {a b x d P t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hbase : a * x ≤ P) (hline : b * x - d ≤ P)
    (ht : b * t - d ≤ a * t) (hbig : 101 ≤ exp (a * t)) :
    exp (-d) * (exp (b*x)-1) ≤ 101/100 * (exp P - 1) := by
  rcases le_total t x with htx | hxt
  · exact charge_large hline (hbig.trans
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left htx ha.le).trans hbase)))
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, mul_zero, exp_zero, sub_self, mul_zero]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_le_exp ((mul_nonneg ha.le (le_of_eq hx)).trans hbase)))
  have hax : 1 < exp (a*x) := one_lt_exp_iff.mpr (mul_pos ha hx)
  have hat : 1 < exp (a*t) := lt_of_lt_of_le (by norm_num) hbig
  have sec := (convexOn_rpow ((one_le_div ha).mpr hab)).secant_mono
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (exp_pos _).le)
    (Set.mem_Ici.mpr (exp_pos _).le) hax.ne' hat.ne'
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt ha.le))
  simp only [one_rpow, ← exp_mul] at sec
  rw [show a*x*(b/a) = b*x by field_simp, show a*t*(b/a) = b*t by field_simp] at sec
  have hsec := mul_le_mul_of_nonneg_left sec (exp_pos (-d)).le
  rw [← mul_div_assoc, ← mul_div_assoc] at hsec
  have hbound := (div_le_iff₀ (sub_pos.mpr hat)).mpr (charge_large ht hbig)
  apply ((div_le_iff₀ (sub_pos.mpr hax)).mp (hsec.trans hbound)).trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (exp_le_exp.mpr hbase) _) (by norm_num)

private theorem exp_lower : 101 ≤ exp (279849 / 5000000 * 84) := by
  have h : (101:ℕ) * scale ≤ lower 47 10 := by decide +kernel
  have h' : (101:ℝ) * scale ≤ lower 47 10 := by exact_mod_cast h
  have hh := h'.trans (lower_le 47 10 (by decide))
  apply le_trans _ (exp_le_exp.mpr (show (47:ℕ) / ((10:ℕ):ℝ) ≤ 279849 / 5000000 * 84 by norm_num))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < scale by exact_mod_cast scale_pos)
  rwa [mul_comm (exp _)]

/-- Penalty for dropping the exponential's constant term in the order bands
starting at 220. -/
@[expose] noncomputable def Line.penalty : Line → ℝ
  | .base => 1
  | _ => 101/100

theorem Line.charge (l : Line) {m : ℕ} (hm : 220 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    exp (-(l.cost * (m : ℝ) / denominator)) *
        (exp (l.slope / (denominator : ℝ) * x)-1) ≤
      l.penalty * (exp (envelope m x)-1) := by
  have ha : 279849 / 5000000 * x ≤ envelope m x :=
    le_max_of_le_left (le_max_left _ _)
  have hl := l.le_envelope m x
  unfold Line.value at hl
  have hm' : (220:ℝ) ≤ m := by exact_mod_cast hm
  cases l with
  | base =>
    simp only [penalty, cost, Nat.cast_zero, zero_mul, zero_div, neg_zero, exp_zero,
      one_mul]
    apply sub_le_sub_right (exp_le_exp.mpr _) _
    simpa only [cost, Nat.cast_zero, zero_mul, zero_div, sub_zero] using hl
  | low | mid | high =>
    apply charge_crossover (by norm_num) _ hx ha hl _ exp_lower
    · norm_num [slope, denominator]
    · norm_num [slope, cost, denominator]
      linarith only [hm']

/-- Drop the constant term and truncate the exponential series. -/
theorem exp_sum_succ_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ i ∈ range n, y^(i+1) / (i+1).factorial) ≤ exp y - 1 := by
  have h := sum_le_exp_of_nonneg hy (n+1)
  rw [sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  exact le_sub_iff_add_le.mpr h

/-- The positive-degree terms using a single slope have mass at most
the budget assigned to that slope times `exp P - 1`. -/
theorem group_sum_le (n : ℕ) {b d q w x P : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hq : 0 < q) (hw : 0 ≤ w)
    (h : exp (-d) * (exp (b * x) - 1) ≤ q * (exp P - 1)) :
    (∑ i ∈ range n, (w / q * exp (-d) * b^(i+1)) * x^(i+1) / (i+1).factorial) ≤
      w * (exp P-1) := by
  calc
    _ = w / q * (exp (-d) * ∑ i ∈ range n, (b*x)^(i+1) / (i+1).factorial) := by
      simp only [mul_sum, mul_pow]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ w / q * (q * (exp P-1)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (exp_sum_succ_le n (mul_nonneg hb hx)) (exp_pos _).le).trans h) (div_nonneg hw hq.le)
    _ = _ := by field_simp

/-- The comparison with the maximum of four exponentials. The finite set may
index any number of slopes. Each positive degree only needs one witness.
The quantities `w i` bound the maxima of the charged coefficients. -/
theorem sum_le_of_groups {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℕ → ℝ)
    (b d q w : ι → ℝ) {x P : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hq : ∀ i ∈ s, 0 < q i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hbudget : ∑ i ∈ s, w i ≤ 1)
    (hcharge : ∀ i ∈ s, exp (-(d i)) * (exp (b i * x) - 1) ≤ q i * (exp P - 1))
    (hc : ∀ j < n, ∃ i ∈ s, c (j + 1) * exp (d i) * q i ≤ w i * b i ^ (j + 1)) :
    1 + (∑ j ∈ range n, c (j+1) * x^(j+1) / (j+1).factorial) ≤ exp P := by
  let f (i : ι) (j : ℕ) :=
    (w i / q i * exp (-(d i)) * b i^(j+1)) * x^(j+1) / (j+1).factorial
  have hf (j : ℕ) (hj : j ∈ range n) :
      c (j+1) * x^(j+1) / (j+1).factorial ≤ ∑ i ∈ s, f i j := by
    obtain ⟨i,hi,hi'⟩ := hc j (mem_range.mp hj)
    have hn (k : ι) (hk : k ∈ s) : 0 ≤ f k j := by
      have := hw k hk
      have := hq k hk
      have := hb k hk
      unfold f
      positivity
    apply le_trans _ (single_le_sum hn hi)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
    have hqi := hq i hi
    rw [exp_neg]
    field_simp
    linarith only [hi']
  rw [add_comm, ← le_sub_iff_add_le]
  apply (sum_le_sum hf).trans
  rw [sum_comm]
  have hg (i : ι) (hi : i ∈ s) : ∑ j ∈ range n, f i j ≤ w i * (exp P-1) :=
    group_sum_le n (hb i hi) hx (hq i hi) (hw i hi) (hcharge i hi)
  apply (sum_le_sum hg).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (one_le_exp hP)) hbudget

/-- The four comparison lines available to the certificate checker. -/
@[expose] def Line.all : Finset Line := {.base, .low, .mid, .high}

theorem Line.mem_all (l : Line) : l ∈ Line.all := by cases l <;> decide

/-- Use the four permanent bounds directly with the improved crossover
penalty at cap 3.75. -/
theorem sum_le_envelope (n : ℕ) (c : ℕ → ℝ) (w : Line → ℝ)
    {m : ℕ} (hm : 220 ≤ m) {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ l, 0 ≤ w l) (hbudget : ∑ l ∈ Line.all, w l ≤ 1)
    (hc : ∀ j < n, ∃ l : Line,
      c (j + 1) * exp (l.cost * (m : ℝ) / denominator) * l.penalty ≤
        w l * (l.slope / (denominator : ℝ)) ^ (j + 1)) :
    1 + (∑ j ∈ range n, c (j+1) * x^(j+1) / (j+1).factorial) ≤ exp (envelope m x) := by
  have hP : 0 ≤ envelope m x :=
    le_max_of_le_left (le_max_of_le_left (by positivity))
  apply sum_le_of_groups Line.all n c (fun l => l.slope / (denominator : ℝ))
    (fun l => l.cost * (m : ℝ) / denominator) Line.penalty w hx hP
    (fun _ _ => by positivity) _ (fun l _ => hw l) hbudget (fun l _ => l.charge hm hx)
  · intro j hj
    obtain ⟨l,hl⟩ := hc j hj
    exact ⟨l,l.mem_all,hl⟩
  · intro l _
    cases l <;> norm_num [Line.penalty]

/-- With no lower order threshold the ratio of the two slopes suffices
for the penalty. This form permits the base slope to vary. -/
theorem sum_le_of_ratios {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℕ → ℝ)
    (b d w : ι → ℝ) {a x P : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hbase : a * x ≤ P)
    (hb : ∀ i ∈ s, a ≤ b i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hbudget : ∑ i ∈ s, w i ≤ 1) (hline : ∀ i ∈ s, b i * x - d i ≤ P)
    (hc : ∀ j < n, ∃ i ∈ s, c (j + 1) * exp (d i) * (b i / a) ≤ w i * b i ^ (j + 1)) :
    1 + (∑ j ∈ range n, c (j+1) * x^(j+1) / (j+1).factorial) ≤ exp P :=
  sum_le_of_groups s n c b d (fun i => b i / a) w hx ((mul_nonneg ha.le hx).trans hbase)
    (fun i hi => ha.le.trans (hb i hi)) (fun i hi => div_pos (ha.trans_le (hb i hi)) ha)
    hw hbudget (fun i hi => charge_ratio ha (hb i hi) hx hbase (hline i hi)) hc

end LiebAll.Cycles
