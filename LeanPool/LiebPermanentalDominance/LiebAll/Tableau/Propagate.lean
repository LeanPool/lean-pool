/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Interval
public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Mean

/-!
# Propagating growth and mean-support bounds together

At each order take the smaller of the growth bound and the mean-support bound
when the latter applies. An optional upward rounding after each step allows
bounded-precision computation. Any feasible extraction order gives a valid bound.
-/

public section

namespace Lieb.Tableau

open Finset

variable {n k l lo hi : ℕ} {A U G : ℝ}

/-- The mean-support upper bound for the next order. -/
@[expose] noncomputable def meanCap (k : ℕ) (χ : ℝ) : ℝ :=
  (k + 1 : ℝ) * χ / (1 + χ)

/-- The part of the truncated moment difference contributed by supports through `H`. -/
@[expose] noncomputable def shortSum (H : ℕ) (E : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (H + 1),
    (H + 1 - j : ℝ) * ((Nat.descFactorial (k + 1) j : ℝ) * E j)

/-- The recurrence for the restricted second moment. Taking `up = id` gives exact arithmetic. -/
@[expose] noncomputable def momentBound (rate : ℕ → ℝ) (H : ℕ) (E : ℕ → ℝ) (up : ℝ → ℝ) :
    ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let v := (1 + rate k) * momentBound rate H E up k
    let b := (H + 1 : ℝ) - meanCap k (rate k)
    up (if 0 < b then min v (shortSum H E k / b) else v)

theorem moment_le_bound (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hk : k ≤ lo)
    (hA : 0 ≤ A) (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq p ≤ U * (n : ℝ) ^ 2) (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (H : ℕ) (E : ℕ → ℝ) (hE : ∀ j ≤ H, mass p j ≤ E j)
    (up : ℝ → ℝ) (hup : ∀ x, x ≤ up x) :
    moment p (hk.trans hlo) ≤ momentBound (intervalRate lo hi A U G) H E up k := by
  induction k with
  | zero => simp [momentBound]
  | succ k ih =>
    have hχ := intervalRate_nonneg p hlo hhi hk hA hU hG
    have hg := moment_succ_le_interval p hlo hhi hk hA hcap hU hG
    have hv := hg.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
      (add_nonneg zero_le_one hχ))
    rw [momentBound]
    refine le_trans ?_ (hup _)
    split
    · rename_i hcut
      exact le_min hv (moment_le_of_mean p _ H hχ hg (sub_pos.mp hcut) E hE)
    · exact hv

/-- Extract the derangement mass at any positive support using a propagated bound. -/
theorem supportMass_le_bound (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k ≤ lo) (hl : l ≤ k) (hpos : 0 < l)
    (hA : 0 ≤ A) (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq p ≤ U * (n : ℝ) ^ 2) (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (H : ℕ) (E : ℕ → ℝ) (hE : ∀ j ≤ H, mass p j ≤ E j)
    (up : ℝ → ℝ) (hup : ∀ x, x ≤ up x) :
    supportMass p (hl.trans (hk.trans hlo)) ≤
      (momentBound (intervalRate lo hi A U G) H E up k - 1) / (k.descFactorial l : ℝ) :=
  (supportMass_le p _ hl hpos).trans (div_le_div_of_nonneg_right
    (sub_le_sub (moment_le_bound p hlo hhi hk hA hcap hU hG H E hE up hup) le_rfl) (by positivity))

@[simp] theorem mass_zero (p : Nat.Partition n) : mass p 0 = 1 := by
  have h := moment_range p (Nat.zero_le n)
  simpa only [moment_zero, Nat.zero_add, sum_range_one, Nat.descFactorial_zero, Nat.cast_one,
    one_mul] using h.symm

@[simp] theorem mass_one (p : Nat.Partition n) : mass p 1 = 0 := by
  unfold mass
  split
  · have hempty : fpfPerms 1 = ∅ := by
      ext σ
      simp only [fpfPerms, mem_filter, notMem_empty, iff_false]
      exact fun h => h.2 0 (Subsingleton.elim _ _)
    simp [supportMass, hempty]
  · rfl

end Lieb.Tableau
