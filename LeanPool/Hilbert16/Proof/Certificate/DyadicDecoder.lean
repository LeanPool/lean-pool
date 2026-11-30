/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Algebra.GroupWithZero.Basic
public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision

/-!
# Soundness and exactness of the signed dyadic decoder

Source: `literature/source/verify_template.py`, input convention at lines 3–4,
scale at lines 12–13, and decoder at lines 21–28. DAG node: `R01_DyadicDecoder`.

The statement concerns the existing integer-pair decoder at scale `2 ^ 960`.
Every signed input is enclosed, and a nonnegative shifted exponent gives an exact
singleton. The enclosure and order pair is the specification required by
`ArithmeticCorrect.dyadic_sound`; the exactness clause is retained independently.
This is the independent witness's decoder, without identification with the missing
original attachment. The directed-division proof dependency is not yet stated.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Every signed dyadic input is enclosed by ordered decoded endpoints, with exact
endpoints whenever its exponent plus the fixed precision is nonnegative.

Source: `literature/source/verify_template.py`, lines 3–4, 12–13 and 21–28;
DAG node `R01_DyadicDecoder`. The proof uses `R01_DirectedDivision`,
`M_R01_RealZpowAdd` (`zpow_add₀`), and `M_R01_RealZpowNatCast` (`zpow_natCast`).

Proof. Write p = (m,e), S = 2^960 in the integers, s = (S : real),
j = e+960, z = (m : real)*2^e, and I = dyadic p. Positivity of 2 gives S > 0
and s > 0, while preservation of natural powers by integer casts gives s = 2^960.
By `zpow_natCast` and `zpow_add₀` at the nonzero real base 2,
2^(e+960) = 2^e * 2^960. Rearranging multiplication gives s*z = m*2^j.
For any integer endpoints (l,u), dividing the inequalities l <= s*z <= u by
s > 0 is exactly their enclosure predicate. These inequalities also imply
(l : real) <= (u : real), hence l <= u by reflection of integer casts.

If j >= 0, put h = j.toNat. Its integer cast equals j, so `zpow_natCast`
identifies 2^j with the natural power 2^h. Put v = m*(2 : integer)^h.
Preservation of multiplication and natural powers by casts gives (v : real) = s*z.
The true branch of the existing decoder is (v,v). Thus it is ordered, and dividing
the equality by s proves that both interpreted endpoints equal z. This proves both
enclosure and all three exactness conclusions, including the boundary j = 0.

If j < 0, put h = (-j).toNat and d = (2 : integer)^h. Then (h : integer) = -j
and d > 0. Casts and `zpow_natCast` give (d : real) = (2 : real)^h.
Using `zpow_add₀` at j and (h : integer), whose sum is zero, gives
(2 : real)^j * (d : real) = 1. Dividing by the positive d gives
(2 : real)^j = 1/d, so s*z = (m : real)/(d : real).
The false branch of the decoder is (m / d, ceilDiv m d), where integer division
is Euclidean division. The signed real bounds of `R01_DirectedDivision` give
(m / d : integer) <= (m : real)/(d : real) <= (ceilDiv m d : real),
with the left integer quotient cast to the reals. The scaled enclosure criterion
above proves enclosure and order. The exactness implication has a false antecedent
in this branch.

The two cases exhaust all integer j. No step assumes a sign for m. At m = 0
both endpoints are zero; negative shifts may also be exact when d divides m.
For example, m = -3 and e = -962 give (-1,0), whereas m = -4 at the same exponent
gives (-1,-1). Thus the statement does not assert distinct endpoints after rounding. -/
theorem dyadic_decoder (p : ℤ × ℤ) :
    let I := dyadic p
    let z := dyadicValue p
    (I.Ordered ∧ I.Encloses z) ∧
      (0 ≤ p.2 + (bits : ℤ) →
        I.1 = I.2 ∧ (I.1 : ℝ) / (scale : ℝ) = z ∧ (I.2 : ℝ) / (scale : ℝ) = z) := by
  rcases p with ⟨m, e⟩
  dsimp only
  have hs : 0 < (scale : ℝ) := by
    exact Int.cast_pos.mpr (pow_pos (by decide : (0 : ℤ) < 2) bits)
  have hscale : (scale : ℝ) = (2 : ℝ) ^ (bits : ℤ) := by
    simp only [scale, Int.cast_pow, Int.cast_ofNat, zpow_natCast]
  have hscaled : dyadicValue (m, e) * (scale : ℝ) =
      (m : ℝ) * (2 : ℝ) ^ (e + (bits : ℤ)) := by
    rw [dyadicValue, hscale, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact mul_assoc _ _ _
  by_cases hj : 0 ≤ e + (bits : ℤ)
  · have hv : ((m * (2 : ℤ) ^ (e + (bits : ℤ)).toNat : ℤ) : ℝ) /
        (scale : ℝ) = dyadicValue (m, e) := by
      apply (div_eq_iff (ne_of_gt hs)).2
      rw [hscaled]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg hj]
    simp only [dyadic, ite_eq_left hj, ScaledInterval.Ordered,
      ScaledInterval.Encloses, ScaledInterval.toSet, Set.mem_Icc, hv, le_refl,
      and_self, implies_true]
  · let d : ℤ := 2 ^ (-(e + (bits : ℤ))).toNat
    have hd : 0 < d := pow_pos (by decide : (0 : ℤ) < 2) _
    have hdR : 0 < (d : ℝ) := Int.cast_pos.mpr hd
    have hjneg : 0 ≤ -(e + (bits : ℤ)) := neg_nonneg.mpr (le_of_not_ge hj)
    have hcancel : (2 : ℝ) ^ (e + (bits : ℤ)) * (d : ℝ) = 1 := by
      simp only [d, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg hjneg, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel,
          zpow_zero]
    have hquot : dyadicValue (m, e) * (scale : ℝ) = (m : ℝ) / (d : ℝ) := by
      rw [hscaled, (eq_div_iff (ne_of_gt hdR)).2 hcancel, mul_one_div]
    have hl := (directedDivision_correct.floor_bounds m d hd).1
    have hu := (directedDivision_correct.ceil_bounds m d hd).2
    simp only [dyadic, ite_eq_right hj]
    refine ⟨⟨?_, ?_⟩, fun h ↦ (hj h).elim⟩
    · exact Int.cast_le.mp (hl.trans hu)
    · exact ⟨(div_le_iff₀ hs).2 (hquot ▸ hl), (le_div_iff₀ hs).2 (hquot ▸ hu)⟩

end Hilbert16.Certificate.IntervalProgram
