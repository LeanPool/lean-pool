/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Extrema
public import LeanPool.CarberyRectangle.Grid
public import LeanPool.CarberyRectangle.Ranked
public import LeanPool.CarberyRectangle.Order
public import LeanPool.CarberyRectangle.NewCorners

/-!
# Open squares in the revised construction

The inclusive spans in the two orientations have exponents `n + k - s + 1` and
`n - k`, where `n` and `k` are the digit counts of the ambient and selected
fields. Their product gains the factor `3 / 3 ^ s` in the rectangle area.
-/

@[expose] public section

namespace Carbery.GridSelection
open Set MeasureTheory

variable {n s : ℕ} {L : Type*} (D : GridSelection n s L)

/-- Index a pair by reversed digits of the first coordinate, then digits of the second. -/
def axis (T : DigitTower n) : T.F × T.F ≃ Fin (3 ^ (2 ^ n + 2 ^ n)) :=
  Order.label T.digits.toEquiv

private theorem oriented_span (hs : 0 < s) {T : DigitTower n} {k : L}
    {p p' q q' : T.F × T.F} (h : D.OrientedBlock T k p p' q q') :
    (Grid.span (axis T p).val (axis T p').val * Grid.span (axis T q).val (axis T q').val) *
      3 ^ s ≤ 3 * 3 ^ (2 ^ n + 2 ^ n) := by
  let w := 2 ^ D.level k
  let a := 2 ^ n
  have hwa : w ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) (D.level_le k)
  have hsw : s ≤ w := D.s_le k
  have hcut : w - s + 1 ≤ a := by omega
  obtain ⟨ha, hc, hd⟩ := h
  have row := Order.high_block T.digits.toEquiv hcut p p' ha
  have col := Order.low_block T.digits.toEquiv hwa q q' hc (by
    intro j hj
    have e := (T.mem_V _ _).mp hd j hj
    simp only [map_sub, Pi.sub_apply, sub_eq_zero] at e
    exact e.symm)
  apply (Nat.mul_le_mul_right (3 ^ s) (Nat.mul_le_mul row col)).trans
  rw [← pow_add, ← pow_add]
  change 3 ^ (a + (w - s + 1) + (a - w) + s) ≤ 3 * 3 ^ (a + a)
  rw [show a + (w - s + 1) + (a - w) + s = a + a + 1 by omega, pow_succ, mul_comm]

/-- The fixed-row count determines the area of the open region, and the four
marked corners bound the area of all its supported rectangles. -/
theorem grid_example (hs : 0 < s) (T : DigitTower n) (t : ℕ)
    (ht : ∀ p : T.F × T.F, Nat.card {q // D.Marked T p q} = t) :
    ∃ S : Finset (Fin (3 ^ (2 ^ n + 2 ^ n)) × Fin (3 ^ (2 ^ n + 2 ^ n))),
      (volume (Grid.region S)).toReal = (t : ℝ) / ((3 : ℝ) ^ (2 ^ n)) ^ 2 ∧
      maxRectangleArea (Grid.region S) ≤ 3 / ((3 : ℝ) ^ s * (3 ^ (2 ^ n)) ^ 2) := by
  let N := 3 ^ (2 ^ n + 2 ^ n)
  let e := axis T
  let A := Ranked.entries e (D.Marked T)
  have hN : 0 < N := by dsimp [N]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : 0 < (3 : ℝ) ^ s := by positivity
  have heq : (N : ℝ) = ((3 : ℝ) ^ (2 ^ n)) ^ 2 := by simp [N, pow_two, pow_add]
  have hcard : A.card = N * t := Ranked.card_entries e _ t ht
  refine ⟨A, ?_, ?_⟩
  · rw [Grid.volume_region hN, hcard, Nat.cast_mul, ← heq]
    field_simp
  · rw [← heq]
    apply maxRectangleArea_le (by positivity)
    intro x₁ x₂ y₁ y₂ hm
    have hSpans : ∀ i k j l : Fin N,
        (i, j) ∈ A → (k, j) ∈ A → (k, l) ∈ A → (i, l) ∈ A →
        (Grid.span i.val k.val : ℝ) * (Grid.span j.val l.val : ℝ) ≤ 3 * (N : ℝ) / (3 : ℝ) ^ s := by
      intro i k j l hij hkj hkl hil
      apply (le_div_iff₀ hP).2
      obtain ⟨u, hu | hu⟩ := D.rectangle_blocks hs
        ((Ranked.mem_entries ..).mp hij) ((Ranked.mem_entries ..).mp hil)
        ((Ranked.mem_entries ..).mp hkj) ((Ranked.mem_entries ..).mp hkl)
      · have hh := D.oriented_span hs hu
        simp only [e, Equiv.apply_symm_apply] at hh
        exact_mod_cast hh
      · have hh := D.oriented_span hs hu
        simp only [e, Equiv.apply_symm_apply] at hh
        rw [mul_comm (Grid.span i.val k.val : ℝ) (Grid.span j.val l.val : ℝ)]
        exact_mod_cast hh
    have hh := Grid.scaled_area_le hN hSpans hm
    apply (le_div_iff₀ (mul_pos hP hNr)).2
    apply (mul_le_mul_iff_left₀ hNr).mp
    calc
      (|x₁ - x₂| * |y₁ - y₂| * (3 ^ s * N)) * N =
          (|x₁ - x₂| * |y₁ - y₂| * (N : ℝ) ^ 2) * 3 ^ s := by ring
      _ ≤ _ := (le_div_iff₀ hP).mp hh

end Carbery.GridSelection
