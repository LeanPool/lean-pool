/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
import LeanPool.KPZDirectedLandscape.TASEP.RightHit.Backward

/-! Uniqueness of the normalized backward recursion on the permitted half-line. -/

public section

namespace KPZDirectedLandscape.TASEP

private theorem right_hit_halfline_ext (b : ℤ) (f g : ℤ → ℝ)
    (hanchor : f b = g b)
    (hsub : ∀ w ≤ b, f (w - 1) - f w = g (w - 1) - g w) :
    ∀ z ≤ b, f z = g z := by
  have hoffset (k : ℕ) : f (b - k) = g (b - k) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, sub_zero] using hanchor
    | succ k ih =>
      have heq := hsub (b - (k : ℤ)) (by omega)
      rw [ih] at heq
      rw [show b - ((k + 1 : ℕ) : ℤ) = (b - (k : ℤ)) - 1 by omega]
      exact sub_left_inj.mp heq
  intro z hz
  have heq := hoffset (b - z).toNat
  rw [Int.toNat_of_nonneg (by omega), show b - (b - z) = z by omega] at heq
  exact heq

/-- Identify one preterminal row once the next row is known through the current barrier. -/
theorem right_hit_normalized_row (b c last : ℤ) (bs : List ℤ) (centers : List ℤ)
    (hnext : ∀ w ≤ b, rightFirstHitAtLast (c :: bs) w / (2 : ℝ) ^ w =
      boundaryPolynomial centers last w) :
    ∀ z ≤ b, rightFirstHitAtLast (b :: c :: bs) z / (2 : ℝ) ^ z =
      boundaryPolynomial (b :: centers) last z := by
  apply right_hit_halfline_ext b
  · rw [right_hit_preterminal_anchor, zero_div, boundaryPolynomial_cons_anchor]
  · intro w hw
    rw [right_hit_normalized_sub _ _ _ hw, boundaryPolynomial_cons_sub, hnext w hw]

end KPZDirectedLandscape.TASEP
