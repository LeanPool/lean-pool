/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Outward reciprocal of a positive fixed-scale interval

Source: `literature/source/verify_template.py`, interval interpretation at line 4,
precision and scale at lines 12–13, ceiling division at lines 17–18, and reciprocal
before squaring at lines 71–72. DAG node: `R01_IntervalReciprocal`.

This module states correctness of the existing integer reciprocal formula for the
independent 960-bit certificate. It retains positivity of both input denominators,
nonnegativity and order of the output, and positivity of every enclosed input value.
The rounded lower output endpoint can be zero, even for a positive singleton input.
No equality with the manuscript's missing original certificate is asserted.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- The directed reciprocal encloses the reciprocal of every value in a positive interval.

Source: `literature/source/verify_template.py`, lines 4, 12–13, 17–18 and 71–72.
DAG node: `R01_IntervalReciprocal`. The integer formula is the source's; the proof
below elaborates its enclosure justification using `R01_DirectedDivision` and
`M_R01_PositiveReciprocalAntitone` (`one_div_le_one_div_of_le`).

Proof. Write X = (l,u), S = scale = 2^960 in the integers, s = (S : real),
a = (l : real), b = (u : real), q = S^2 / u using integer Euclidean division,
and c = ceilDiv (S^2) l. The definition gives reciprocal X = (q,c). Positivity
of the integer power of 2 gives S > 0, hence s > 0. The hypotheses 0 < l and
l <= u give 0 < u and, by integer casts, 0 < a <= b. Thus both integer
denominators are strictly positive. Casts preserve powers, so (S^2 : real) = s^2.
Unfolding the existing enclosure definition, X.Encloses z means a/s <= z <= b/s.

For any such z, positivity of a/s gives z > 0. Apply positive reciprocal
antitonicity to z <= b/s and a/s <= z to obtain
1/(b/s) <= 1/z <= 1/(a/s). Since a,b,s are nonzero, field cancellation
rewrites the outer terms as s/b and s/a. Multiplication by s > 0 gives
s^2/b <= s*(1/z) <= s^2/a.

Apply `directedDivision_correct.floor_bounds` to S^2 and the positive denominator
u, taking its weak lower bound, and `directedDivision_correct.ceil_bounds` to
S^2 and the positive denominator l, taking its weak upper bound. After casts
these give (q : real) <= s^2/b and s^2/a <= (c : real). Combining the inequalities
and dividing by s > 0 proves q/s <= 1/z <= c/s, precisely the output enclosure.
Together with z > 0 this proves the universal clause without assuming output order.

For output order, the point z0 = a/s lies in X: its lower inequality is reflexive
and its upper inequality follows from a <= b and s > 0. The enclosure just proved
gives q/s <= 1/z0 <= c/s. Transitivity, multiplication by s > 0, and reflection
of integer casts give q <= c, which is the existing Ordered predicate.

Finally S^2 >= 0. The nonneg field of `directedDivision_correct` at (S^2,u)
gives 0 <= q; the same field at (S^2,l) gives
0 <= S^2 / l <= ceilDiv (S^2) l = c, so 0 <= c. Assemble these conclusions
with positivity of l,u and the universal enclosure and positivity statement.

All inequalities allow equality, so positive singletons and endpoint values are
included. At l = u = S the result is (S,S), and at l = u = 1 it is (S^2,S^2).
At l = u = S^2+1 the result is (0,1); hence strict positivity of the output's
lower endpoint would be false and is deliberately not claimed. Zero, negative,
and reversed input intervals are excluded by the stated hypotheses. -/
theorem interval_reciprocal (X : ScaledInterval) (hX : X.Ordered) (hpos : 0 < X.1) :
    let R := reciprocal X
    0 < X.1 ∧ 0 < X.2 ∧ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.Ordered ∧
      ∀ z : ℝ, X.Encloses z → 0 < z ∧ R.Encloses (1 / z) := by
  have hs : 0 < (scale : ℝ) :=
    Int.cast_pos.mpr (pow_pos (by decide : (0 : ℤ) < 2) bits)
  have hu : 0 < X.2 := hpos.trans_le hX
  have hl : 0 < (X.1 : ℝ) / (scale : ℝ) :=
    div_pos (Int.cast_pos.mpr hpos) hs
  have hnormalize (d : ℤ) :
      ((scale ^ 2 : ℤ) : ℝ) / (d : ℝ) / (scale : ℝ) =
        1 / ((d : ℝ) / (scale : ℝ)) := by
    rw [one_div, inv_div, Int.cast_pow, pow_two, div_div,
      mul_comm (d : ℝ) (scale : ℝ), mul_div_mul_left _ _ hs.ne']
  have hlo : ((reciprocal X).1 : ℝ) / (scale : ℝ) ≤
      1 / ((X.2 : ℝ) / (scale : ℝ)) := by
    rw [← hnormalize X.2]
    exact div_le_div_of_nonneg_right
      (directedDivision_correct.floor_bounds (scale ^ 2) X.2 hu).1 hs.le
  have hhi : 1 / ((X.1 : ℝ) / (scale : ℝ)) ≤
      ((reciprocal X).2 : ℝ) / (scale : ℝ) := by
    rw [← hnormalize X.1]
    exact div_le_div_of_nonneg_right
      (directedDivision_correct.ceil_bounds (scale ^ 2) X.1 hpos).2 hs.le
  have hencloses : ∀ z : ℝ, X.Encloses z →
      0 < z ∧ (reciprocal X).Encloses (1 / z) := by
    intro z hz
    have hzpos : 0 < z := hl.trans_le hz.1
    exact ⟨hzpos, hlo.trans (one_div_le_one_div_of_le hzpos hz.2),
      (one_div_le_one_div_of_le hl hz.1).trans hhi⟩
  have hpoint : X.Encloses ((X.1 : ℝ) / (scale : ℝ)) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr hX) hs.le⟩
  have hbounds := (hencloses _ hpoint).2
  have hordered : (reciprocal X).Ordered :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hs).mp (hbounds.1.trans hbounds.2))
  have hnonneg := directedDivision_correct.nonneg (scale ^ 2) X.1 (sq_nonneg scale) hpos
  exact ⟨hpos, hu,
    (directedDivision_correct.nonneg (scale ^ 2) X.2 (sq_nonneg scale) hu).1,
    hnonneg.1.trans hnonneg.2, hordered, hencloses⟩

end Hilbert16.Certificate.IntervalProgram
