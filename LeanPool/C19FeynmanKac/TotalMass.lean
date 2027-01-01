/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Reversibility

/-! # Dual mass balance for the finite C19 killed semigroup -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

/-- For a finite matrix, summing the evolved payoff by initial site equals
summing its column masses against the terminal payoff. -/
theorem killedKernel_total_duality (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) (t : ℝ) :
    (∑ x, (killedKernel L V t *ᵥ f) x) =
      ∑ y, (∑ x, killedKernel L V t x y) * f y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- Symmetry identifies every column total with the row total at the
same endpoint, including on a one-site periodic grid. -/
theorem killedKernel_column_row (L : ℕ) [NeZero L]
    (V : Site L → ℝ) (t : ℝ) (y : Site L) :
    (∑ x, killedKernel L V t x y) =
      (∑ x, killedKernel L V t y x) := by
  apply Finset.sum_congr rfl
  intro x _
  exact killedKernel_symmetric L V t x y

/-- Free C19 hopping preserves the total payoff on every finite periodic
cell, not merely the payoff of a constant function. -/
theorem freeKernel_total_conserved (L : ℕ) [NeZero L]
    (f : Site L → ℝ) {rate t : ℝ} (hrate : rate ≠ 0) :
    (∑ x, (killedKernel L (fun _ => 0) t *ᵥ f) x) = ∑ x, f x := by
  rw [killedKernel_total_duality]
  apply Finset.sum_congr rfl
  intro y _
  rw [killedKernel_column_row,
    freeKernel_row_mass L hrate y, one_mul]

/-- Nonnegative killing makes total nonnegative mass nonincreasing in
imaginary time. The result uses reciprocity as well as row substochasticity. -/
theorem killedKernel_total_le (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x, (killedKernel L V t *ᵥ f) x) ≤ ∑ x, f x := by
  rw [killedKernel_total_duality]
  apply Finset.sum_le_sum
  intro y _
  rw [killedKernel_column_row]
  have hm := killedKernel_row_mass_le_one L V hrate ht hV0 hV y
  calc
    (∑ x, killedKernel L V t y x) * f y ≤ 1 * f y :=
      mul_le_mul_of_nonneg_right hm (hf y)
    _ = f y := one_mul _

/-- The total surviving mass is nonnegative for nonnegative initial
payoffs. This is a global consequence of entrywise positivity. -/
theorem killedKernel_total_nonneg (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∑ x, (killedKernel L V t *ᵥ f) x := by
  apply Finset.sum_nonneg
  intro x _
  exact periodic_payoff_nonneg L V f hrate ht hV0 hV hf x

/-- A signed payoff is pointwise dominated in absolute value by evolving
its absolute value. This is an order property of the same native kernel. -/
theorem killedKernel_abs_payoff_le (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    |(killedKernel L V t *ᵥ f) x| ≤
      (killedKernel L V t *ᵥ (fun y => |f y|)) x := by
  change |∑ y, killedKernel L V t x y * f y| ≤
    ∑ y, killedKernel L V t x y * |f y|
  calc
    |∑ y, killedKernel L V t x y * f y| ≤
        ∑ y, |killedKernel L V t x y * f y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, killedKernel L V t x y * |f y| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_of_nonneg
        (killedKernel_nonneg L V hrate ht hV0 hV x y)]

/-- The finite killed C19 evolution is an ℓ¹ contraction. This controls
any signed terminal payoff, not just the unit survival observable. -/
theorem killedKernel_l1_contracts (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate) :
    (∑ x, |(killedKernel L V t *ᵥ f) x|) ≤ ∑ x, |f x| := by
  calc
    (∑ x, |(killedKernel L V t *ᵥ f) x|) ≤
        ∑ x, (killedKernel L V t *ᵥ (fun y => |f y|)) x := by
      apply Finset.sum_le_sum
      intro x _
      exact killedKernel_abs_payoff_le L V f hrate ht hV0 hV x
    _ ≤ ∑ x, |f x| :=
      killedKernel_total_le L V (fun x => |f x|) hrate ht hV0 hV
        (fun x => abs_nonneg (f x))

/-- For a payoff uniformly bounded in absolute value, the same killed
kernel cannot enlarge the largest absolute site response. -/
theorem killedKernel_linf_contracts (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c)
    (x : Site L) :
    |(killedKernel L V t *ᵥ f) x| ≤ c := by
  have hnonneg (y : Site L) : 0 ≤ |f y| := abs_nonneg _
  have hbound := (periodic_payoff_bounds L V (fun y => |f y|)
    hrate ht hV0 hV hc (fun y => ⟨hnonneg y, hf y⟩) x).2
  exact (killedKernel_abs_payoff_le L V f hrate ht hV0 hV x).trans hbound

/-- Two arbitrary terminal payoffs cannot separate in ℓ¹ under the same
killed evolution. This is the finite-volume stability estimate for data. -/
theorem killedKernel_l1_nonexpansive (L : ℕ) [NeZero L]
    (V f g : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate) :
    (∑ x, |(killedKernel L V t *ᵥ f) x -
      (killedKernel L V t *ᵥ g) x|) ≤
      ∑ x, |f x - g x| := by
  have h := killedKernel_l1_contracts L V (f - g) hrate ht hV0 hV
  simp only [Matrix.mulVec_sub, Pi.sub_apply] at h
  exact h

/-- The same data stability holds in the sitewise maximum norm, with no
factor depending on the size of the periodic box. -/
theorem killedKernel_linf_nonexpansive (L : ℕ) [NeZero L]
    (V f g : Site L → ℝ) {rate t c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hc : 0 ≤ c) (hfg : ∀ x, |f x - g x| ≤ c)
    (x : Site L) :
    |(killedKernel L V t *ᵥ f) x -
      (killedKernel L V t *ᵥ g) x| ≤ c := by
  have h := killedKernel_linf_contracts L V (f - g)
    hrate ht hV0 hV hc (fun y => hfg y) x
  simpa only [Matrix.mulVec_sub, Pi.sub_apply] using h

/-- Total variation of an arbitrary signed payoff is nonincreasing between
any two nonnegative observation times for the same static killing field. -/
theorem killedKernel_l1_antitone_time (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t u : ℝ}
    (hrate : 0 < rate) (_ht : 0 ≤ t) (hu : 0 ≤ u)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate) :
    (∑ x, |(killedKernel L V (t + u) *ᵥ f) x|) ≤
      ∑ x, |(killedKernel L V t *ᵥ f) x| := by
  have hcomp (x : Site L) :
      (killedKernel L V (t + u) *ᵥ f) x =
        (killedKernel L V u *ᵥ (killedKernel L V t *ᵥ f)) x := by
    simpa only [killedKernel, add_comm t u] using
      periodic_payoff_composition L V f u t x
  simp_rw [hcomp]
  exact killedKernel_l1_contracts L V (killedKernel L V t *ᵥ f)
    hrate hu hV0 hV

/-- A uniform bound already observed at time `t` remains valid after a
further interval `u`; the box size does not enter the estimate. -/
theorem killedKernel_linf_persists (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t u c : ℝ}
    (hrate : 0 < rate) (hu : 0 ≤ u)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hc : 0 ≤ c)
    (htBound : ∀ x, |(killedKernel L V t *ᵥ f) x| ≤ c)
    (x : Site L) :
    |(killedKernel L V (t + u) *ᵥ f) x| ≤ c := by
  have hcomp := periodic_payoff_composition L V f u t x
  rw [add_comm u t] at hcomp
  change (killedKernel L V (t + u) *ᵥ f) x =
    (killedKernel L V u *ᵥ (killedKernel L V t *ᵥ f)) x at hcomp
  rw [hcomp]
  exact killedKernel_linf_contracts L V _ hrate hu hV0 hV hc htBound x

end
end C19FeynmanKac
