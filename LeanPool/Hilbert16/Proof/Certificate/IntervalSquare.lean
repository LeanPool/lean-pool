/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision

/-!
# Outward squaring of a nonnegative fixed-scale interval

Source: `literature/source/verify_template.py`, interval interpretation at line 4,
precision and scale at lines 12–13, ceiling division at lines 17–18, and repeated
squaring at lines 73–74. DAG node: `R01_IntervalSquare`.

This module states correctness of the existing square operation at scale `2 ^ 960`.
It retains nonnegativity of both output endpoints, output order, and nonnegativity
and square enclosure for every enclosed input value. Zero endpoints are allowed.
The single import also supplies the existing interval definitions and Mathlib's
`mul_self_le_mul_self`. No aggregate arithmetic or exponential correctness is assumed.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Directed squaring encloses the square of every value in a nonnegative interval.

Source: `literature/source/verify_template.py`, lines 4, 12–13, 17–18 and 73–74.
DAG node: `R01_IntervalSquare`; proof dependencies: `R01_DirectedDivision` and
`M_R01_NonnegativeSquareMonotone` (`mul_self_le_mul_self`). The source supplies
the endpoint formulas; the following proof justifies their enclosure.

Proof. Write X = (l,u), S = scale = 2^960 in the integers, s = (S : real),
L = (l : real), U = (u : real), q = l^2 / S using integer Euclidean division,
and c = ceilDiv (u^2) S. By definition square X = (q,c). Positivity of the
integer power of 2 gives S > 0 and hence s > 0. The hypotheses give 0 <= l <= u;
integer casts preserve order, so 0 <= L <= U. The existing enclosure definition
says that X.Encloses z is L/s <= z <= U/s. Since s > 0, these bounds give
L <= s*z <= U and z >= 0, hence also s*z >= 0.

Apply `mul_self_le_mul_self` to L <= s*z with 0 <= L, and to s*z <= U with
0 <= s*z. Rewriting products as squares gives L^2 <= s^2*z^2 <= U^2.
Divide by s > 0 and cancel one scale factor to obtain
L^2/s <= s*z^2 <= U^2/s. There is no division by an endpoint or interval width.

The weak lower bound of `directedDivision_correct.floor_bounds` at l^2,S gives
(q : real) <= ((l^2 : integer) : real)/s = L^2/s. The weak upper bound of
`directedDivision_correct.ceil_bounds` at u^2,S gives
U^2/s = ((u^2 : integer) : real)/s <= (c : real). Combining these with the
previous bounds gives (q : real) <= s*z^2 <= (c : real). Divide by s > 0
to obtain q/s <= z^2 <= c/s, exactly (square X).Encloses (z^2).
Together with z >= 0, this proves the universal clause without assuming output order.

Both integer numerators l^2 and u^2 are nonnegative. The nonneg field of
`directedDivision_correct` at l^2,S gives 0 <= q. At u^2,S it gives
0 <= u^2 / S <= ceilDiv (u^2) S = c, so also 0 <= c.

For output order use z0 = L/s. Reflexivity and L <= U with s > 0 show that
X.Encloses z0. Applying the enclosure already proved gives q/s <= z0^2 <= c/s.
Transitivity, multiplication by s > 0, and reflection of integer casts yield q <= c,
which is (square X).Ordered. Assemble this with the two endpoint nonnegativity
claims and the universal nonnegativity and enclosure statement.

All inequalities are weak: X = (0,0) yields (0,0), and a zero lower endpoint
is permitted. The input (1,1) yields (0,1), enclosing 1/s^2, so a singleton
need not stay a singleton. For every nonnegative integer k, (k*S,k*S) yields
the exact singleton (k^2*S,k^2*S); there is no upper bound on input magnitudes.
The sign hypothesis is necessary: (-S,S) encloses zero, but its raw square
is (S,S), which does not enclose zero squared. Reversed endpoints are excluded.
-/
theorem interval_square (X : ScaledInterval) (hX : X.Ordered) (hnonneg : 0 ≤ X.1) :
    let R := square X
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.Ordered ∧
      ∀ z : ℝ, X.Encloses z → 0 ≤ z ∧ R.Encloses (z ^ 2) := by
  have hscale : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) bits
  have hs : 0 < (scale : ℝ) := Int.cast_pos.mpr hscale
  have hl : 0 ≤ (X.1 : ℝ) / (scale : ℝ) :=
    div_nonneg (by exact_mod_cast hnonneg) hs.le
  have hnormalize (n : ℤ) :
      ((n ^ 2 : ℤ) : ℝ) / (scale : ℝ) / (scale : ℝ) =
        ((n : ℝ) / (scale : ℝ)) ^ 2 := by
    rw [Int.cast_pow, div_pow, div_div, pow_two (scale : ℝ)]
  have hlo : ((square X).1 : ℝ) / (scale : ℝ) ≤
      ((X.1 : ℝ) / (scale : ℝ)) ^ 2 := by
    rw [← hnormalize X.1]
    exact div_le_div_of_nonneg_right
      (directedDivision_correct.floor_bounds (X.1 ^ 2) scale hscale).1 hs.le
  have hhi : ((X.2 : ℝ) / (scale : ℝ)) ^ 2 ≤
      ((square X).2 : ℝ) / (scale : ℝ) := by
    rw [← hnormalize X.2]
    exact div_le_div_of_nonneg_right
      (directedDivision_correct.ceil_bounds (X.2 ^ 2) scale hscale).2 hs.le
  have hencloses : ∀ z : ℝ, X.Encloses z →
      0 ≤ z ∧ (square X).Encloses (z ^ 2) := by
    intro z hz
    have hznonneg : 0 ≤ z := hl.trans hz.1
    have hlow : ((X.1 : ℝ) / (scale : ℝ)) ^ 2 ≤ z ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hl hz.1
    have hupp : z ^ 2 ≤ ((X.2 : ℝ) / (scale : ℝ)) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hznonneg hz.2
    exact ⟨hznonneg, hlo.trans hlow, hupp.trans hhi⟩
  have hpoint : X.Encloses ((X.1 : ℝ) / (scale : ℝ)) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr hX) hs.le⟩
  have hbounds := (hencloses _ hpoint).2
  have hordered : (square X).Ordered :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hs).mp (hbounds.1.trans hbounds.2))
  have hu := directedDivision_correct.nonneg (X.2 ^ 2) scale (sq_nonneg X.2) hscale
  exact ⟨(directedDivision_correct.nonneg (X.1 ^ 2) scale (sq_nonneg X.1) hscale).1,
    hu.1.trans hu.2, hordered, hencloses⟩

end Hilbert16.Certificate.IntervalProgram
