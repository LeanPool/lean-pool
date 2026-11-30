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
public import LeanPool.Hilbert16.Proof.Certificate.DyadicDecoder
public import LeanPool.Hilbert16.Proof.Certificate.IntervalMultiplication
public import LeanPool.Hilbert16.Proof.Certificate.IntervalReciprocal
public import LeanPool.Hilbert16.Proof.Certificate.IntervalSquare

/-!
# Arithmetic soundness for the independent fixed-scale interval checker

Source: `literature/source/verify_template.py`, lines 17–45, 64–65, 71–74 and 84–89;
arithmetic underlying the manuscript §4.1, lines 389–396.
DAG node: `R01_DyadicArithmetic`.

The proposition below specifies the existing integer operations at scale `2 ^ 960`.
Its operation fields match the arithmetic fields of `IntervalProgram.Correct`, while
its rounding fields also expose the ingredients needed by the reduced Taylor loop.
It imports only the raw program, so the arithmetic proof does not depend on exponential
soundness. All five operation-specific proof dependencies are still unstated at delivery.
There are no hypotheses asserting that a numerical checker or a certificate succeeds.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Correctness specification for the arithmetic fragment of the independent checker.
Source: `verify_template.py`, lines 17–45, 64–65, 71–74 and 84–89;
DAG `R01_DyadicArithmetic`. This record contains only propositions about the existing
data definitions. Restricted operations retain their explicit domain hypotheses. -/
structure ArithmeticCorrect : Prop where
  /-- The fixed denominator in source line 13 is positive, also after casting to the reals. -/
  scale_pos : 0 < scale ∧ 0 < (scale : ℝ)
  /-- Source interval convention, line 4: multiplication by the scale clears denominators. -/
  encloses_iff_scaled : ∀ (X : ScaledInterval) (x : ℝ),
    X.Encloses x ↔ (X.1 : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (X.2 : ℝ)
  /-- Source interval convention, line 4: ordered endpoints give a nonempty real interval. -/
  ordered_iff_exists : ∀ X : ScaledInterval, X.Ordered ↔ ∃ x : ℝ, X.Encloses x
  /-- Source lines 17–18: signed downward/upward division for positive denominators. -/
  rounded_division : ∀ (n d : ℤ), 0 < d →
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
      (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ)
  /-- Source lines 64–65: both roundings are monotone in the signed numerator. -/
  rounded_division_monotone : ∀ d : ℤ, 0 < d →
    Monotone (fun n : ℤ ↦ n / d) ∧ Monotone (fun n : ℤ ↦ ceilDiv n d)
  /-- Source lines 64–65: exact integer thresholds used for the upper Taylor term bound. -/
  rounded_division_thresholds : ∀ (n d k : ℤ), 0 < d →
    (k ≤ n / d ↔ k * d ≤ n) ∧ (ceilDiv n d ≤ k ↔ n ≤ k * d)
  /-- Source lines 64–65 and 71–74: nonnegative numerators have ordered nonnegative bounds. -/
  rounded_division_nonneg : ∀ (n d : ℤ), 0 ≤ n → 0 < d →
    0 ≤ n / d ∧ n / d ≤ ceilDiv n d
  /-- Source line 65: upward rounding of a positive quotient is at least one. -/
  ceilDiv_pos : ∀ (n d : ℤ), 0 < n → 0 < d → 1 ≤ ceilDiv n d
  /-- Source lines 21–28: all signed dyadic inputs, including negative exponents. -/
  dyadic_sound : ∀ p : ℤ × ℤ,
    (dyadic p).Ordered ∧ (dyadic p).Encloses (dyadicValue p)
  /-- Source lines 31–32: addition on ordered intervals. -/
  add_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (add X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (add X Y).Encloses (x + y)
  /-- Source lines 35–36: negation reverses endpoints. -/
  neg_sound : ∀ X : ScaledInterval, X.Ordered →
    (neg X).Ordered ∧ ∀ x : ℝ, X.Encloses x → (neg X).Encloses (-x)
  /-- Source lines 39–40: subtraction is addition after interval negation. -/
  sub_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (sub X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (sub X Y).Encloses (x - y)
  /-- Source lines 43–45: all four corner products, with no sign restrictions. -/
  mul_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (mul X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (mul X Y).Encloses (x * y)
  /-- Source lines 71–72: a strictly positive input lower endpoint permits reciprocal. -/
  reciprocal_sound : ∀ X : ScaledInterval, X.Ordered → 0 < X.1 →
    0 ≤ (reciprocal X).1 ∧ (reciprocal X).Ordered ∧
      ∀ x : ℝ, X.Encloses x → (reciprocal X).Encloses (1 / x)
  /-- Source lines 73–74: squaring permits zero but requires a nonnegative lower endpoint. -/
  square_sound : ∀ X : ScaledInterval, X.Ordered → 0 ≤ X.1 →
    0 ≤ (square X).1 ∧ (square X).Ordered ∧
      ∀ x : ℝ, X.Encloses x → (square X).Encloses (x ^ 2)
  /-- Source lines 64–65: rounding encloses a nonnegative multiple of an enclosed term.
  The real term is in integer units; the denominator may be `d * (k + 1)`. -/
  rounded_term_update : ∀ (p q a d : ℤ) (v : ℝ),
    0 ≤ a → 0 < d → (p : ℝ) ≤ v → v ≤ (q : ℝ) →
      ((p * a / d : ℤ) : ℝ) ≤ v * (a : ℝ) / (d : ℝ) ∧
        v * (a : ℝ) / (d : ℝ) ≤ (ceilDiv (q * a) d : ℝ)
  /-- Source lines 64–65: ordered nonnegative terms stay ordered and nonnegative. -/
  rounded_term_nonneg : ∀ (p q a d : ℤ),
    0 ≤ p → p ≤ q → 0 ≤ a → 0 < d →
      0 ≤ p * a / d ∧ p * a / d ≤ ceilDiv (q * a) d
  /-- Source line 65: a positive upper term and multiplier keep the upper term at least one. -/
  rounded_term_pos : ∀ (q a d : ℤ),
    0 < q → 0 < a → 0 < d → 1 ≤ ceilDiv (q * a) d
  /-- Source lines 84–89: only a successful test asserts a strict real sign. -/
  strictSign_sound : ∀ (X : ScaledInterval) (x : ℝ) (s : ℤ),
    X.Ordered → X.Encloses x → strictSign X = some s →
      (s = 1 ∧ 0 < x) ∨ (s = -1 ∧ x < 0)
  /-- Source lines 84–89: an interval enclosing zero is rejected by the sign test. -/
  strictSign_zero : ∀ X : ScaledInterval, X.Encloses 0 → strictSign X = none

/-- Unconditional arithmetic soundness of the independent 960-bit interval program.

Source: `literature/source/verify_template.py`, lines 17–45, 64–65, 71–74 and 84–89;
the manuscript §4.1, lines 389–396, supplies the integer-interval proof route.
DAG node: `R01_DyadicArithmetic`. Its proof dependencies are `R01_DirectedDivision`,
`R01_DyadicDecoder`, `R01_IntervalMultiplication`, `R01_IntervalReciprocal`, and
`R01_IntervalSquare`.

Proof. Write S = 2^960 and s = (S : real). Both are positive. Multiplying the two
endpoint inequalities by s gives the scaled enclosure equivalence. For ordered (l,u),
l/s belongs to the interval. Conversely an enclosed real implies l/s <= u/s; multiplying
by s and reflecting integer casts gives l <= u. This proves the nonemptiness criterion.

For d > 0, Euclidean division writes n = d*q + r with 0 <= r < d, hence
q <= n/d < q+1. Applying this to -n and negating gives the upper bound
n/d <= -((-n)/d) = ceilDiv(n,d), including for negative n. The quotient q is the
largest integer at most n/d, and ceilDiv(n,d) the least integer at least n/d.
These characterizations give the two threshold equivalences after multiplication by d,
and monotonicity in n. Both roundings vanish at zero, so a nonnegative numerator
has nonnegative bounds. The lower bound is at most the upper bound by their real
enclosure and reflection of casts. A positive real quotient forces its integer upper
bound to be at least one. These are the conclusions of `R01_DirectedDivision`.

For a dyadic (m,e), multiply its exact real value m*2^e by s. If j = e+960 >= 0,
this is the integer m*2^j, so the decoder returns an exact singleton. If j < 0,
it is m/2^(-j), with positive integer denominator; directed rounding bounds it.
Dividing by s proves enclosure in both branches. Nonemptiness gives orderedness.
This is `R01_DyadicDecoder` and allows zero or negative mantissas.

For addition, add the two lower and two upper real endpoint inequalities; integer
casts and division distribute over the sums. Negation reverses the inequalities and
exchanges the endpoints. Subtraction is their composition. The endpoint integer
inequalities also give orderedness for each output without a supplied real witness.

For multiplication, set X=(l,u), Y=(v,w). A real product on the rectangle lies
between the minimum and maximum of lv, lw, uv, uw after rescaling by s^2:
fix either coordinate and use the extrema of a linear function, then do the same
for the other coordinate. This works also across zero and for singleton intervals.
The integer output endpoints are the outward roundings of those corner integers
divided by S. Dividing by s gives enclosure of the real product. Applying this to
the two lower endpoints gives a witness for output orderedness. This is exactly
`R01_IntervalMultiplication`.

For reciprocal, 0 < l <= u makes both integer denominators positive, and every
enclosed x is positive. The decreasing map x -> 1/x has extrema s/u and s/l;
in integer units these are S^2/u and S^2/l. Directed rounding gives enclosure,
nonnegative lower output and orderedness. A zero rounded lower endpoint is allowed.
For square, 0 <= l <= u makes x -> x^2 increasing on the input interval, whose
scaled extrema are l^2/S and u^2/S. Directed rounding again gives enclosure,
nonnegative lower output and orderedness; consequently the upper endpoint is also
nonnegative. These are `R01_IntervalReciprocal` and `R01_IntervalSquare`.

For a term update, multiply p <= v <= q (in real casts) by a/d >= 0. The resulting
outer bounds are (p*a)/d and (q*a)/d. Apply downward rounding to the first integer
numerator and upward rounding to the second. This proves the real update enclosure
with no sign restriction on p or v. If 0 <= p <= q, both products are nonnegative;
division nonnegativity and monotonicity give the displayed ordered nonnegative bounds.
If q and a are positive, their product is positive, so its upward quotient is at
least one. In a Taylor step substitute its positive denominator d*(k+1); no Taylor
series, loop-termination or exponential result is used here.

Finally unfold strictSign. In its first branch l > 0, the returned integer is 1
and every enclosed x satisfies x >= l/s > 0. Otherwise, if u < 0, the returned
integer is -1 and x <= u/s < 0. The last branch returns none and cannot satisfy
a successful-test hypothesis. If zero is enclosed, l <= 0 <= u by scaling, so
both strict tests fail and the result is none. No converse asserting that a failed
test forces an enclosed value to vanish is claimed. -/
theorem arithmetic_correct : ArithmeticCorrect := by
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) bits
  have hs : 0 < (scale : ℝ) := Int.cast_pos.mpr hS
  have hscaled (X : ScaledInterval) (x : ℝ) :
      X.Encloses x ↔ (X.1 : ℝ) ≤ (scale : ℝ) * x ∧
        (scale : ℝ) * x ≤ (X.2 : ℝ) := by
    change (X.1 : ℝ) / (scale : ℝ) ≤ x ∧ x ≤ (X.2 : ℝ) / (scale : ℝ) ↔ _
    rw [div_le_iff₀ hs, le_div_iff₀ hs, mul_comm x (scale : ℝ)]
  have hordered (X : ScaledInterval) : X.Ordered ↔ ∃ x : ℝ, X.Encloses x := by
    constructor
    · intro hX
      exact ⟨(X.1 : ℝ) / (scale : ℝ), le_rfl,
        div_le_div_of_nonneg_right (Int.cast_le.mpr hX) hs.le⟩
    · rintro ⟨x, hx⟩
      exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hs).mp (hx.1.trans hx.2))
  have hadd (X Y : ScaledInterval) (hX : X.Ordered) (hY : Y.Ordered) :
      (add X Y).Ordered ∧ ∀ x y : ℝ,
        X.Encloses x → Y.Encloses y → (add X Y).Encloses (x + y) := by
    refine ⟨add_le_add hX hY, ?_⟩
    intro x y hx hy
    change ((X.1 + Y.1 : ℤ) : ℝ) / (scale : ℝ) ≤ x + y ∧
      x + y ≤ ((X.2 + Y.2 : ℤ) : ℝ) / (scale : ℝ)
    simp only [Int.cast_add, add_div]
    exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
  have hneg (X : ScaledInterval) (hX : X.Ordered) :
      (neg X).Ordered ∧ ∀ x : ℝ, X.Encloses x → (neg X).Encloses (-x) := by
    refine ⟨neg_le_neg hX, ?_⟩
    intro x hx
    change ((-X.2 : ℤ) : ℝ) / (scale : ℝ) ≤ -x ∧
      -x ≤ ((-X.1 : ℤ) : ℝ) / (scale : ℝ)
    simp only [Int.cast_neg, neg_div]
    exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  refine
    { scale_pos := ⟨hS, hs⟩
      encloses_iff_scaled := hscaled
      ordered_iff_exists := hordered
      rounded_division := fun n d hd ↦
        ⟨(directedDivision_correct.floor_bounds n d hd).1,
          (directedDivision_correct.ceil_bounds n d hd).2⟩
      rounded_division_monotone := directedDivision_correct.monotone
      rounded_division_thresholds := directedDivision_correct.thresholds
      rounded_division_nonneg := directedDivision_correct.nonneg
      ceilDiv_pos := directedDivision_correct.ceil_pos
      dyadic_sound := fun p ↦ (dyadic_decoder p).1
      add_sound := hadd
      neg_sound := hneg
      sub_sound := ?_
      mul_sound := mul_sound
      reciprocal_sound := ?_
      square_sound := ?_
      rounded_term_update := ?_
      rounded_term_nonneg := ?_
      rounded_term_pos := ?_
      strictSign_sound := ?_
      strictSign_zero := ?_ }
  · intro X Y hX hY
    have hYneg := hneg Y hY
    have hsum := hadd X (neg Y) hX hYneg.1
    refine ⟨hsum.1, ?_⟩
    intro x y hx hy
    simpa only [sub, sub_eq_add_neg] using hsum.2 x (-y) hx (hYneg.2 y hy)
  · intro X hX hpos
    have h := interval_reciprocal X hX hpos
    exact ⟨h.2.2.1, h.2.2.2.2.1, fun x hx ↦ (h.2.2.2.2.2 x hx).2⟩
  · intro X hX hnonneg
    have h := interval_square X hX hnonneg
    exact ⟨h.1, h.2.2.1, fun x hx ↦ (h.2.2.2 x hx).2⟩
  · intro p q a d v ha hd hp hq
    have haR : 0 ≤ (a : ℝ) := Int.cast_nonneg ha
    have hdR : 0 ≤ (d : ℝ) := (Int.cast_pos.mpr hd).le
    have hlo := (directedDivision_correct.floor_bounds (p * a) d hd).1
    have hhi := (directedDivision_correct.ceil_bounds (q * a) d hd).2
    rw [Int.cast_mul] at hlo hhi
    exact ⟨hlo.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp haR) hdR),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq haR) hdR).trans hhi⟩
  · intro p q a d hp hpq ha hd
    have h := directedDivision_correct.nonneg (p * a) d (mul_nonneg hp ha) hd
    exact ⟨h.1, h.2.trans ((directedDivision_correct.monotone d hd).2
      (mul_le_mul_of_nonneg_right hpq ha))⟩
  · intro q a d hq ha hd
    exact directedDivision_correct.ceil_pos (q * a) d (mul_pos hq ha) hd
  · intro X x s _ hx hsign
    by_cases hlo : 0 < X.1
    · have heq : (1 : ℤ) = s := by
        simpa only [strictSign, ite_eq_left hlo, Option.some.injEq] using hsign
      exact Or.inl ⟨heq.symm, (div_pos (Int.cast_pos.mpr hlo) hs).trans_le hx.1⟩
    · by_cases hhi : X.2 < 0
      · have heq : (-1 : ℤ) = s := by
          simpa only [strictSign, ite_eq_right hlo, ite_eq_left hhi, Option.some.injEq]
            using hsign
        exact Or.inr ⟨heq.symm, hx.2.trans_lt (div_neg_of_neg_of_pos
          (Int.cast_lt_zero.mpr hhi) hs)⟩
      · simp only [strictSign, ite_eq_right hlo, ite_eq_right hhi, reduceCtorEq] at hsign
  · intro X hx
    have h := (hscaled X 0).mp hx
    simp only [mul_zero] at h
    have hlo : ¬0 < X.1 := not_lt.mpr (Int.cast_nonpos.mp h.1)
    have hhi : ¬X.2 < 0 := not_lt.mpr (Int.cast_nonneg_iff.mp h.2)
    simp only [strictSign, ite_eq_right hlo, ite_eq_right hhi]

end Hilbert16.Certificate.IntervalProgram
