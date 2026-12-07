/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Sliding sums and bounded prefix losses

Overhang beyond the cutoff is retained. For a bounded logarithmic loss,
replacing the starts of a window by all starts before the cutoff incurs
only a fixed loss depending on the window length.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators

/-- Shifting a nonpositive sum by `d` costs at most `d * L` when each loss is at most `L`. -/
theorem prefix_sum_le_shifted_of_bounded_loss (f : ℕ → ℝ) (L : ℝ)
    (hnonpos : ∀ i, f i ≤ 0) (hmin : ∀ i, -L ≤ f i) (N d : ℕ) :
    ∑ i ∈ Finset.range N, f i ≤
      (∑ i ∈ Finset.range N, f (d+i)) + (d : ℝ) * L := by
  let first := ∑ i ∈ Finset.range d, f i
  let last := ∑ i ∈ Finset.range d, f (N+i)
  let base := ∑ i ∈ Finset.range N, f i
  let shift := ∑ i ∈ Finset.range N, f (d+i)
  have he : first + shift = base + last := by
    rw [← Finset.sum_range_add f d N, ← Finset.sum_range_add f N d, Nat.add_comm]
  have hfirst : first ≤ 0 := Finset.sum_nonpos (fun i _ => hnonpos i)
  have hlast : -(d : ℝ) * L ≤ last := by
    calc
      -(d : ℝ) * L = ∑ i ∈ Finset.range d, -L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ last := Finset.sum_le_sum (fun i _ => hmin (N+i))
  change base ≤ shift + (d : ℝ) * L
  apply sub_nonneg.mp
  calc
    0 ≤ (last + (d : ℝ) * L) - first := by
      apply sub_nonneg.mpr
      exact hfirst.trans (by
        have h := add_le_add_right hlast ((d : ℝ) * L)
        rw [neg_mul, add_neg_cancel] at h
        simpa only [add_comm] using h)
    _ = shift + (d : ℝ) * L - base := by
      have h : last = first + shift - base := by
        rw [he, add_sub_cancel_left]
      rw [h]
      ring

/-- Summing all length-`n` sliding windows controls `n` times the initial sum up to boundary loss.
-/
theorem prefix_sum_le_sliding_of_bounded_loss (f : ℕ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hnonpos : ∀ i, f i ≤ 0) (hmin : ∀ i, -L ≤ f i) (N n : ℕ) :
    (n : ℝ) * (∑ i ∈ Finset.range N, f i) ≤
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range n, f (i+j)) +
      (n : ℝ) * ((n : ℝ) * L) := by
  have hh (j : ℕ) (hj : j ∈ Finset.range n) :
      (∑ i ∈ Finset.range N, f i) ≤
        (∑ i ∈ Finset.range N, f (i+j)) + (n : ℝ) * L := by
    have h := prefix_sum_le_shifted_of_bounded_loss f L hnonpos hmin N j
    simp_rw [Nat.add_comm j] at h
    exact h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hL) _)
  have h := Finset.sum_le_sum hh
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at h
  exact h

/-- An upper bound for the mean sampled block score controls prefix score
per letter, with a uniform boundary error that tends to zero. -/
theorem prefix_average_le_of_sliding_score (f : ℕ → ℝ) (L C : ℝ)
    (hL : 0 ≤ L) (hnonpos : ∀ i, f i ≤ 0) (hmin : ∀ i, -L ≤ f i)
    (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (hs : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range n, f (i + j)) / (N : ℝ) ≤ C) :
    (∑ i ∈ Finset.range N, f i) / (N : ℝ) ≤ C / (n : ℝ) + (n : ℝ) * L / (N : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h := prefix_sum_le_sliding_of_bounded_loss f L hL hnonpos hmin N n
  have hh := h.trans (add_le_add_left ((div_le_iff₀ hN').mp hs) ((n : ℝ) * ((n : ℝ) * L)))
  have hdiv := div_le_div_of_nonneg_right hh (mul_pos hn' hN').le
  have e₁ : ((n : ℝ) * (∑ i ∈ Finset.range N, f i)) / ((n : ℝ) * (N : ℝ)) =
      (∑ i ∈ Finset.range N, f i) / (N : ℝ) :=
    mul_div_mul_left _ _ hn'.ne'
  have e₂ : (C * (N : ℝ) + (n : ℝ) * ((n : ℝ) * L)) / ((n : ℝ) * (N : ℝ)) =
      C / (n : ℝ) + (n : ℝ) * L / (N : ℝ) := by
    field_simp [hn'.ne', hN'.ne']
  rw [e₁, e₂] at hdiv
  exact hdiv

end Agafonov.Algthermo
