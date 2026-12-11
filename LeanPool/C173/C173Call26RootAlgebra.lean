/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Init.Grind
public import Init.Grind.Ordered.Field

/-! # Scalar algebra for C173 strong square-root contrast transfer

The density values are represented as squares of their nonnegative roots.
The a.e. and strong L² steps are separate. -/

@[expose] public section

namespace C173.Call26
open Std Lean.Grind

variable {R : Type} [CommRing R]

/-- If a bounded multiplier is the reciprocal of the root sum, the scaled
root contrast equals the multiplier times the scaled density contrast.
No separate reciprocal moment of either density occurs. -/
theorem root_difference_good (a b t m : R) (hm : m*(a+b)=1) :
    t*(a-b)=m*(t*(a^2-b^2)) := by
  have h := congrArg (fun x : R => t*(a-b)*x) hm
  grind

/-- The correct split of the root contrast near its limit. In particular
the limiting multiplier is the reciprocal of 1+1, not 1 or 1/4. -/
theorem multiplier_error_split (m l d q : R) :
    m*d-l*q=m*(d-q)+(m-l)*q := by
  grind

/-- The quarter in squared Hellinger is obtained only after taking the
square of the half-scaled strong root contrast. -/
theorem quarter_from_half (t half quarter : R) (h : half^2=quarter) :
    (half*t)^2=quarter*t^2 := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem square_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hxy hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hxy (le_trans hx hxy)
  grind

/-- A density at or above the cutoff forces its own root above the chosen
safe threshold; the other root can vanish. -/
theorem root_sum_ge_on_good (a b c ρ : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcut : c^2 ≤ ρ) (hgood : ρ ≤ a^2 ∨ ρ ≤ b^2) : c ≤ a+b := by
  have key (x : R) (hx : 0 ≤ x) (hg : ρ ≤ x^2) : c ≤ x := by
    rcases LinearOrder.trichotomy c x with hlt | he | hgt
    · exact Preorder.le_of_lt hlt
    · exact he ▸ le_refl c
    · have hh := OrderedRing.mul_lt_mul_of_pos_right hgt
        (Preorder.lt_of_le_of_lt hx hgt)
      have hh' := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt hgt) hx
      grind
  rcases hgood with h | h
  · have := key a ha h
    grind
  · have := key b hb h
    grind

/-- Off the good set both roots lie in [0,1]. The squared difference is
bounded by one, allowing its L² mass to be priced by the exceptional set. -/
theorem root_difference_sq_le_one_on_bad (a b ρ : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcut : ρ ≤ 1) (hbad₁ : a^2 < ρ) (hbad₂ : b^2 < ρ) :
    (a-b)^2 ≤ 1 := by
  have key (x : R) (hx : 0 ≤ x) (hg : x^2 < ρ) : x ≤ 1 := by
    rcases LinearOrder.trichotomy x 1 with hlt | he | hgt
    · exact Preorder.le_of_lt hlt
    · exact he ▸ le_refl x
    · have hs := square_mono (OrderedRing.zero_le_one (R := R)) (Preorder.le_of_lt hgt)
      grind
  have h1 := key a ha hbad₁
  have h2 := key b hb hbad₂
  rcases LinearOrder.trichotomy a b with hab | hab | hab
  · have hle : b-a ≤ 1 := by grind
    have hn : 0 ≤ b-a := by grind
    have hs := square_mono hn hle
    grind
  · have hs : (a-b)^2=0 := by grind
    rw [hs]
    exact OrderedRing.zero_le_one
  · have hle : a-b ≤ 1 := by grind
    have hn : 0 ≤ a-b := by grind
    have hs := square_mono hn hle
    grind

end C173.Call26
