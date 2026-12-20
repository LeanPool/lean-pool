/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallCheck

/-! # Small Convex -/

@[expose] public section

namespace Fdf

/-- The polynomial comparison for a negative shadow contribution on the whole cell. -/
def smallF0 (r α e k : ℤ) : ℤ := smallHPoly r α e k
/-- The cap-minus-lower-bound comparison on a small-core cell. -/
def smallF1 (r α e k : ℤ) : ℤ := smallHCap r α e - smallQMin r α e k
/-- The polynomial-upper-minus-lower-bound comparison on a small-core cell. -/
def smallF2 (r α e k : ℤ) : ℤ := smallHPoly r α e k - smallQMin r α e k

/-- Test whether one of the three comparisons is nonpositive at both endpoints of a cell. -/
def smallPiece (r α e lo hi : ℤ) : Bool := decide (
  smallF0 r α e lo ≤ 0 ∧ smallF0 r α e hi ≤ 0 ∨
  smallF1 r α e lo ≤ 0 ∧ smallF1 r α e hi ≤ 0 ∨
  smallF2 r α e lo ≤ 0 ∧ smallF2 r α e hi ≤ 0)

/-- Check the side allowance and endpoint inequalities for a fixed part split and error count.
-/
def smallCellFast (r α e : ℕ) : Bool :=
  let lo := smallLo r α e
  let hi := e / 2
  if lo ≤ hi then
    decide (4 * smallD r α e ≤ smallDA r α e) &&
      smallPiece r α e lo hi
  else true

/-- Check the finite small-core inequalities across every admissible part split at scale `r`. -/
def smallRFast (r : ℕ) : Bool :=
  (List.range (r / 2)).all fun i =>
    let α := i + 1
    let lo := smallElo r α
    (List.range (α * (r - α) - lo)).all fun j => smallCellFast r α (lo + j)

private theorem smallConvexSign (f : ℤ → ℤ) (c x k y : ℤ)
    (hc : 0 ≤ c) (hx : x ≤ k) (hy : k ≤ y)
    (hl : f x ≤ 0) (hh : f y ≤ 0)
    (hf : (y - x) * f k =
      (y - k) * f x + (k - x) * f y - c * (y - x) * (k - x) * (y - k)) : f k ≤ 0 := by
  by_cases hxy : x = y
  · have heq : k = x := by omega
    simpa only [heq] using hl
  · have hz : 0 < y - x := by omega
    have hm : (y - x) * f k ≤ 0 := by
      rw [hf]
      have hh1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hl
      have hh2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) hh
      have hh3 := mul_nonneg (mul_nonneg (mul_nonneg hc hz.le) (sub_nonneg.mpr hx))
        (sub_nonneg.mpr hy)
      linarith only [hh1, hh2, hh3]
    by_contra! hbad
    exact (not_lt_of_ge hm) (mul_pos hz hbad)

theorem smallPieceSound (r α e x k y : ℤ)
    (hA : 0 ≤ smallDA r α e) (hB : 0 ≤ smallDB r α e)
    (hx : x ≤ k) (hy : k ≤ y) (h : smallPiece r α e x y = true) :
    min (smallHCap r α e) (smallHPoly r α e k) ≤ max 0 (smallQMin r α e k) := by
  unfold smallPiece at h
  rcases of_decide_eq_true h with h | h | h
  · apply (min_le_right _ _).trans
    exact (smallConvexSign (smallF0 r α e) (smallDA r α e + smallDB r α e) x k y
      (add_nonneg hA hB) hx hy h.1 h.2 (by
        unfold smallF0 smallHPoly smallPoly smallS smallT
        ring)).trans (le_max_left _ _)
  · apply (min_le_left _ _).trans
    apply le_trans ?_ (le_max_right _ _)
    have hle := smallConvexSign (smallF1 r α e) (smallDB r α e) x k y
      hB hx hy h.1 h.2 (by
        unfold smallF1 smallQMin smallS
        ring)
    unfold smallF1 at hle
    omega
  · apply (min_le_right _ _).trans
    apply le_trans ?_ (le_max_right _ _)
    have hle := smallConvexSign (smallF2 r α e)
      (smallDA r α e + 2 * smallDB r α e) x k y
      (by omega) hx hy h.1 h.2 (by
        unfold smallF2 smallQMin smallHPoly smallPoly smallS smallT
        ring)
    unfold smallF2 at hle
    omega

end Fdf
