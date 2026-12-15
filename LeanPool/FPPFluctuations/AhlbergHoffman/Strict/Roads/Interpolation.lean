/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Fractional telescoping along a two-sided occurrence sequence

The coefficients are the
overlap lengths in the definition of `roadPeriodCost`.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

/-- Piecewise affine extension of an integer-indexed real sequence. -/
def interpolateSequence (f : ℤ → ℝ) (u : ℝ) : ℝ :=
  (1 - (u - (⌊u⌋ : ℤ))) * f ⌊u⌋ + (u - (⌊u⌋ : ℤ)) * f (⌊u⌋ + 1)

/-- Length of the intersection of the road interval with one occurrence's unit interval. -/
def occurrenceOverlap (l r : ℝ) (k : ℤ) : ℝ :=
  max 0 (min r ((k : ℝ) + 1) - max l (k : ℝ))

theorem interpolateSequence_reindex (f g : ℤ → ℝ) (k : ℤ) (c : ℝ)
    (hfg : ∀ j : ℤ, f (j + k) = g j + c) (u : ℝ) :
    interpolateSequence f (u + k) = interpolateSequence g u + c := by
  have hf : u + (k : ℝ) - ((⌊u⌋ + k : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by
    push_cast
    ring
  simp only [interpolateSequence, Int.floor_add_intCast, hf]
  rw [show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, hfg, hfg]
  ring

theorem sum_Icc_telescope (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (f (k + 1) - f k)) = f (b + 1) - f a := by
  have aux (n : ℕ) : (∑ k ∈ Finset.Icc a (a + n), (f (k + 1) - f k)) =
      f (a + n + 1) - f a := by
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
    | succ n ih =>
      have he : Finset.Icc a (a + (n + 1 : ℕ)) =
          insert (a + n + 1) (Finset.Icc a (a + n)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [he, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
      ring
  have he : b = a + ((b - a).toNat : ℤ) := by omega
  simpa only [← he] using aux (b - a).toNat

theorem interpolateSequence_on_interval (f : ℤ → ℝ) (k : ℤ) {u : ℝ}
    (hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    interpolateSequence f u = (1 - (u - k)) * f k + (u - k) * f (k + 1) := by
  by_cases he : u = (k : ℝ) + 1
  · subst u
    have hf : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    simp only [interpolateSequence, hf, Int.cast_add, Int.cast_one]
    ring
  · have hf : ⌊u⌋ = k := Int.floor_eq_iff.2 ⟨hu.1, lt_of_le_of_ne hu.2 he⟩
    simp only [interpolateSequence, hf]

private def clamp (l r x : ℝ) : ℝ := max l (min r x)

private theorem interpolateSequence_clamp_sub (f : ℤ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (k : ℤ) :
    interpolateSequence f (clamp l r ((k : ℝ) + 1)) -
      interpolateSequence f (clamp l r k) = occurrenceOverlap l r k * (f (k + 1) - f k) := by
  by_cases hkl : (k : ℝ) + 1 ≤ l
  · have h0 : min r ((k : ℝ) + 1) - max l (k : ℝ) ≤ 0 :=
      sub_nonpos.2 ((min_le_right _ _).trans (hkl.trans (le_max_left _ _)))
    rw [occurrenceOverlap, max_eq_left h0, zero_mul]
    change interpolateSequence f (max l (min r ((k : ℝ) + 1))) -
      interpolateSequence f (max l (min r (k : ℝ))) = 0
    rw [max_eq_left ((min_le_right r ((k : ℝ) + 1)).trans hkl),
      max_eq_left ((min_le_right r (k : ℝ)).trans (by linarith only [hkl])), sub_self]
  by_cases hrk : r ≤ (k : ℝ)
  · have hrk' : r ≤ (k : ℝ) + 1 := by linarith only [hrk]
    have h0 : min r ((k : ℝ) + 1) - max l (k : ℝ) ≤ 0 :=
      sub_nonpos.2 ((min_le_left _ _).trans (hrk.trans (le_max_right _ _)))
    rw [occurrenceOverlap, max_eq_left h0, zero_mul]
    simp only [clamp, min_eq_left hrk, min_eq_left hrk', max_eq_right hlr, sub_self]
  have hkl' : l ≤ (k : ℝ) + 1 := (lt_of_not_ge hkl).le
  have hrk' : (k : ℝ) ≤ r := (lt_of_not_ge hrk).le
  have hs : max l (k : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨le_max_right _ _, max_le hkl' (by linarith)⟩
  have ht : min r ((k : ℝ) + 1) ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨le_min hrk' (by linarith), min_le_right _ _⟩
  have hst : max l (k : ℝ) ≤ min r ((k : ℝ) + 1) :=
    max_le (le_min hlr hkl') (le_min hrk' (by linarith))
  rw [clamp, clamp, min_eq_right hrk', max_eq_right (le_min hlr hkl'),
    interpolateSequence_on_interval f k ht, interpolateSequence_on_interval f k hs,
    occurrenceOverlap, max_eq_right (sub_nonneg.2 hst)]
  ring

theorem sum_occurrenceOverlap_sub (f : ℤ → ℝ) {l r : ℝ} (hlr : l ≤ r) :
    (∑ k ∈ Finset.Icc ⌊l⌋ ⌈r⌉, occurrenceOverlap l r k * (f (k + 1) - f k)) =
      interpolateSequence f r - interpolateSequence f l := by
  have hab : ⌊l⌋ ≤ ⌈r⌉ := by
    have hh : ((⌊l⌋ : ℤ) : ℝ) ≤ (⌈r⌉ : ℤ) := (Int.floor_le l).trans (hlr.trans (Int.le_ceil r))
    exact_mod_cast hh
  have he : ∀ k : ℤ, occurrenceOverlap l r k * (f (k + 1) - f k) =
      (fun j : ℤ => interpolateSequence f (clamp l r j)) (k + 1) -
        (fun j : ℤ => interpolateSequence f (clamp l r j)) k := by
    intro k
    simpa only [Int.cast_add, Int.cast_one] using (interpolateSequence_clamp_sub f hlr k).symm
  simp_rw [he]
  rw [sum_Icc_telescope (fun j : ℤ => interpolateSequence f (clamp l r j)) hab]
  have hl : clamp l r (⌊l⌋ : ℤ) = l := by
    exact max_eq_left ((min_le_right _ _).trans (Int.floor_le l))
  have hr : clamp l r ((⌈r⌉ + 1 : ℤ) : ℝ) = r := by
    have hh : r ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := by
      have hh := Int.le_ceil r
      push_cast
      linarith only [hh]
    exact (congrArg (max l) (min_eq_left hh)).trans (max_eq_right hlr)
  rw [hl, hr]

theorem interpolateSequence_sub_le_sum (f w : ℤ → ℝ) (hf : ∀ k, f (k + 1) - f k ≤ w k)
    {l r : ℝ} (hlr : l ≤ r) :
    interpolateSequence f r - interpolateSequence f l ≤
      ∑ k ∈ Finset.Icc ⌊l⌋ ⌈r⌉, occurrenceOverlap l r k * w k := by
  rw [← sum_occurrenceOverlap_sub f hlr]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k) (le_max_left _ _)

end AhlbergHoffman.Strict.Roads
