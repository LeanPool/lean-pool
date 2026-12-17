/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Finite
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rescaling around one third

Add D to every numerator and 3D to the common denominator. For a triple,
the signed excess over capacity is unchanged. For smaller configurations
use the uniform upper bound on the item sizes.
-/

@[expose] public section

namespace SlotTree
open Bins Finset
noncomputable section

namespace Bins
variable {I : Type} [Fintype I] {C : ℕ} {w : I → ℕ}

open scoped Classical in
theorem shift (range : TwoThree C w) (D : ℕ) (p : I → ℕ) :
    (∑ i, p i * (w i + D)) ≤ C + 3 * D ↔ (∑ i, p i * w i) ≤ C := by
  have new : TwoThree (C + 3 * D) (fun i => w i + D) := by
    intro i
    have := range i
    change C + 3 * D < 4 * (w i + D) ∧ 2 * (w i + D) < C + 3 * D
    omega
  have eq : (∑ i, p i * (w i + D)) = (∑ i, p i * w i) + (∑ i, p i) * D := by
    simp only [Nat.mul_add, sum_add_distrib, sum_mul]
  constructor
  · intro h
    have cap := at_most_three new (p := p) h
    rw [eq] at h
    by_cases three : (∑ i, p i) = 3
    · rw [three] at h
      omega
    · have h' : 2 * (∑ i, p i * w i) ≤ (∑ i, p i) * C := by
        rw [mul_sum, sum_mul]
        apply sum_le_sum
        intro i _
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (range i).2.le
      have := Nat.mul_le_mul_right C (show (∑ i, p i) ≤ 2 by omega)
      omega
  · intro h
    rw [eq]
    exact Nat.add_le_add h (Nat.mul_le_mul_right D (at_most_three range h))

open scoped Classical in
theorem shift_costs (range : TwoThree C w) (D : ℕ) (M : Model) :
    Costs M (C + 3 * D) (fun i => w i + D) = Costs M C w := by
  simp only [Costs, Allowed, shift range D]

open scoped Classical in
theorem shift_packs (range : TwoThree C w) (D d : ℕ) :
    Packs (C + 3 * D) (fun i => w i + D) d ↔ Packs C w d := by
  unfold Packs Fits
  apply exists_congr
  intro f
  apply forall_congr'
  intro b
  have h := shift range D (fun i => if f i = b then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  convert h using 2 <;> apply sum_congr rfl <;> intros <;> split_ifs <;> rfl

open scoped Classical in
omit [Fintype I] in
theorem shift_close (hC : 0 < C) (range : TwoThree C w) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℕ, TwoThree (C + 3 * D) (fun i => w i + D) ∧
      ∀ i, |((w i + D : ℕ) : ℝ) / ↑(C + 3 * D : ℕ) - 1 / 3| < ε := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((C : ℝ) / ε)
  refine ⟨D, ?_, ?_⟩
  · intro i
    have := range i
    change C + 3 * D < 4 * (w i + D) ∧ 2 * (w i + D) < C + 3 * D
    omega
  · intro i
    have large := (div_lt_iff₀ pos).mp hD
    have hc : (0 : ℝ) < C := by exact_mod_cast hC
    have hi : 2 * (w i : ℝ) < C := by exact_mod_cast (range i).2
    have hd : (0 : ℝ) < C + 3 * (D : ℝ) := by positivity
    push_cast
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (w i)]

end Bins

open scoped Classical in
/-- The observation following Theorem 1 holds for every witness, including
the exact numerical examples, with no change to the gap. -/
theorem Realizes.near_third {n b : ℕ} (h : Realizes n b) {ε : ℝ} (pos : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
      Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
      (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧ IsLeast {d | Packs C w d} b ∧
      ∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3) := by
  obtain ⟨I, hI, C, w, card, hC, range, inj, opt, cost⟩ := h
  obtain ⟨D, range', close⟩ := shift_close hC range pos
  refine ⟨I, hI, C + 3 * D, fun i => w i + D, card, by omega, range', ?_, close, ?_, ?_⟩
  · exact fun i j he => inj (Nat.add_right_cancel he)
  · simpa only [shift_packs range] using opt
  · intro M
    rw [shift_costs range]
    exact cost M

end
end SlotTree
