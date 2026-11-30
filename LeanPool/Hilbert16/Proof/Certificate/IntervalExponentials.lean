/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Analysis.Complex.Exponential
public import LeanPool.Hilbert16.Proof.Certificate.DyadicArithmetic
public import LeanPool.Hilbert16.Proof.Certificate.ReducedTaylorLoop
public import LeanPool.Hilbert16.Proof.Certificate.ExpReconstruction

/-!
# Soundness interface for the independent interval exponential evaluator

Source: `literature/source/verify_template.py`, lines 17–89 and 102–115;
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 389–396.
DAG node: `R01_IntervalExponentials`.

This module states correctness of the actual 960-bit integer program, including the
48-update implementation of the Taylor loop. The finite expression language below merely
composes the existing integer operations; its real semantics uses Mathlib's `Real.exp`.
All evaluation functions are defined by structural recursion, with no analytic proof used
as data. The correctness record is a proposition, and the theorem asserting it has no
certificate-success, numerical-oracle, or analytic-soundness hypothesis.

The original manuscript's unavailable 320-bit attachment is not identified with this
independent checker. Checking the actual coefficients, the 183 brackets, and the derivative
formula belongs to `R02_CertificateChecks`, not to this interface.
-/

@[expose] public section

namespace Hilbert16.Certificate

/-- Finite expressions over the independent checker's unrestricted arithmetic primitives.
Source: `verify_template.py`, lines 21–45, 78–81 and 102–115. Natural-number variable names
allow any finite collection of enclosed inputs. Restricted reciprocal and square operations
are internal to `expAt`; they are not unrestricted expression constructors. -/
inductive IntervalExpr where
  /-- A signed dyadic constant as in source lines 21–28. -/
  | dyadic (value : ℤ × ℤ)
  /-- An input variable supplied with an enclosing interval. -/
  | var (index : ℕ)
  /-- Source interval addition (lines 31–32). -/
  | add (left right : IntervalExpr)
  /-- Source interval negation (lines 35–36). -/
  | neg (arg : IntervalExpr)
  /-- Source interval subtraction (lines 39–40). -/
  | sub (left right : IntervalExpr)
  /-- Source four-corner interval multiplication (lines 43–45). -/
  | mul (left right : IntervalExpr)
  /-- Source endpoint interval exponential (lines 78–81). -/
  | exp (arg : IntervalExpr)

/-- Exact real semantics of a finite checker expression.
Source: the mathematical formula in `verify_template.py`, lines 5–6, and the operations
in lines 102–115. This interpretation makes no claim about the integer evaluator. -/
noncomputable def IntervalExpr.evalReal (values : ℕ → ℝ) : IntervalExpr → ℝ
  | .dyadic p => dyadicValue p
  | .var i => values i
  | .add e f => e.evalReal values + f.evalReal values
  | .neg e => -e.evalReal values
  | .sub e f => e.evalReal values - f.evalReal values
  | .mul e f => e.evalReal values * f.evalReal values
  | .exp e => Real.exp (e.evalReal values)

/-- Total integer evaluation of a finite checker expression.
Source: composition of `verify_template.py`, lines 21–81, as in lines 102–115.
Each constructor invokes precisely the corresponding landed interval-program definition. -/
def IntervalExpr.evalInterval (values : ℕ → ScaledInterval) : IntervalExpr → ScaledInterval
  | .dyadic p => IntervalProgram.dyadic p
  | .var i => values i
  | .add e f => IntervalProgram.add (e.evalInterval values) (f.evalInterval values)
  | .neg e => IntervalProgram.neg (e.evalInterval values)
  | .sub e f => IntervalProgram.sub (e.evalInterval values) (f.evalInterval values)
  | .mul e f => IntervalProgram.mul (e.evalInterval values) (f.evalInterval values)
  | .exp e => IntervalProgram.expInterval (e.evalInterval values)

namespace IntervalProgram

/-- The unconditional primitive-to-expression correctness specification for the checker.
Source: `verify_template.py`, lines 17–89 and 102–115; DAG `R01_IntervalExponentials`.
This is a proposition with explicit conclusions, not an assumption on an abstract evaluator.
The `taylor_terminates` field identifies the first halted state of the original while loop;
the data-level termination of the bounded evaluator alone would not establish this fact. -/
structure Correct : Prop where
  /-- Source lines 17–18: signed downward/upward division for positive denominators. -/
  rounded_division : ∀ (n d : ℤ), 0 < d →
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
      (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ)
  /-- Source lines 21–28: signed dyadic decoding, including negative exponents. -/
  dyadic_sound : ∀ p : ℤ × ℤ,
    (dyadic p).Ordered ∧ (dyadic p).Encloses (dyadicValue p)
  /-- Source lines 31–32: addition on ordered intervals. -/
  add_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (add X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (add X Y).Encloses (x + y)
  /-- Source lines 35–36: negation reverses endpoints. -/
  neg_sound : ∀ X : ScaledInterval, X.Ordered →
    (neg X).Ordered ∧ ∀ x : ℝ, X.Encloses x → (neg X).Encloses (-x)
  /-- Source lines 39–40: subtraction includes negation of the second interval. -/
  sub_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (sub X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (sub X Y).Encloses (x - y)
  /-- Source lines 43–45: all four products are needed, including across zero. -/
  mul_sound : ∀ X Y : ScaledInterval, X.Ordered → Y.Ordered →
    (mul X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (mul X Y).Encloses (x * y)
  /-- Source lines 71–72: reciprocal requires a strictly positive lower endpoint. -/
  reciprocal_sound : ∀ X : ScaledInterval, X.Ordered → 0 < X.1 →
    0 ≤ (reciprocal X).1 ∧ (reciprocal X).Ordered ∧
      ∀ x : ℝ, X.Encloses x → (reciprocal X).Encloses (1 / x)
  /-- Source lines 73–74: square permits a zero lower endpoint, but not a negative one. -/
  square_sound : ∀ X : ScaledInterval, X.Ordered → 0 ≤ X.1 →
    0 ≤ (square X).1 ∧ (square X).Ordered ∧
      ∀ x : ℝ, X.Encloses x → (square X).Encloses (x ^ 2)
  /-- Source lines 56–67: positive denominators and the first halted state, by step 48. -/
  taylor_terminates : ∀ a : ℕ, 0 < a →
    let d := reductionDenominator a
    0 < d ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 48 ∧
      (taylorIterate a d k).k = k ∧
      (taylorIterate a d k).termHi = 1 ∧
      (∀ j : ℕ, j < k → 1 < (taylorIterate a d j).termHi) ∧
      reducedTaylorState a d = taylorIterate a d k
  /-- Source lines 60–70: the last upper partial sum receives exactly one extra unit. -/
  reduced_taylor_sound : ∀ a : ℕ, 0 < a →
    let d := reductionDenominator a
    scale ≤ (reducedTaylorInterval a d).1 ∧
      (reducedTaylorInterval a d).Ordered ∧
      (reducedTaylorInterval a d).Encloses (Real.exp ((a : ℝ) / (d : ℝ)))
  /-- Source lines 51–53: the inclusive negative cutoff encloses a positive tiny value. -/
  cutoff_small : ∀ x : ℤ, x ≤ -(bits : ℤ) * scale →
    0 < Real.exp ((x : ℝ) / (scale : ℝ)) ∧
      Real.exp ((x : ℝ) / (scale : ℝ)) < 1 / (scale : ℝ)
  /-- Source lines 48–75: every integer input has an ordered nonnegative enclosure. -/
  expAt_sound : ∀ x : ℤ,
    0 ≤ (expAt x).1 ∧ (expAt x).Ordered ∧
      (expAt x).Encloses (Real.exp ((x : ℝ) / (scale : ℝ)))
  /-- Source lines 78–81: includes singleton intervals, with no rounded monotonicity premise. -/
  expInterval_sound : ∀ X : ScaledInterval, X.Ordered →
    0 ≤ (expInterval X).1 ∧ (expInterval X).Ordered ∧
      ∀ x : ℝ, X.Encloses x → (expInterval X).Encloses (Real.exp x)
  /-- Source lines 84–89: only a successful test asserts a strict real sign. -/
  strictSign_sound : ∀ (X : ScaledInterval) (x : ℝ) (s : ℤ),
    X.Ordered → X.Encloses x → strictSign X = some s →
      (s = 1 ∧ 0 < x) ∨ (s = -1 ∧ x < 0)
  /-- Source lines 102–115: finite compositions inherit the primitive enclosure guarantees. -/
  expression_sound : ∀ (e : IntervalExpr) (values : ℕ → ℝ)
      (boxes : ℕ → ScaledInterval), (∀ i, (boxes i).Encloses (values i)) →
    (e.evalInterval boxes).Ordered ∧
      (e.evalInterval boxes).Encloses (e.evalReal values)

/-- Correctness of the independent 960-bit interval program and its finite expressions.

Source: `literature/source/verify_template.py`, lines 17–89 and 102–115, elaborating the
Taylor/reciprocal/squaring method in the manuscript §4.1, lines 389–396.
DAG node: `R01_IntervalExponentials`; proof dependencies: `R01_DyadicArithmetic`,
`R01_ReducedTaylorLoop`, and `R01_ExpReconstruction`.

Proof. Write S = 2^960 > 0. For d > 0, Euclidean division n = d*q + r, with
0 ≤ r < d, gives q ≤ n/d. Applying this also to -n gives n/d ≤ ceilDiv(n,d).
These inequalities hold for signed n. In the dyadic decoder, multiplication of the
exact input by S gives either an integer m*2^(e+960), or m/2^(-(e+960)); the two
branches therefore give the claimed enclosure. Addition and reversed-endpoint negation
preserve endpoint inequalities, and subtraction is their composition. A bilinear product
on two intervals lies between the minimum and maximum of its four corner values;
divide the corner integers by S and round outwards. Reciprocal is decreasing on a
positive interval, so its scaled extrema are S^2/u and S^2/l; both denominators are
positive. Squaring is increasing on a nonnegative interval. Their rounded lower endpoints
are nonnegative, and each of these operations preserves order. These are exactly the
primitive conclusions of `R01_DyadicArithmetic`.

For a > 0, put r = size(a) - 940 and d = S*2^r. The binary size inequality
a < 2^size(a), split at size(a) ≤ 940, gives 0 < t = a/d < 2^(-20).
Before the guard stops, induction on k bounds the exact scaled kth Taylor term
S*t^k/k! between the nonnegative rounded terms p_k and q_k, and the scaled partial
sum between L_k and U_k. In particular L_k ≥ S and q_k ≥ 1. Directed division is
monotone; for k < 48, q_k ≤ 2^(960-20*k) implies q_(k+1) ≤ 2^(940-20*k),
since the multiplier t/(k+1) is strictly below 2^(-20). Thus the first guard failure
occurs at 1 ≤ k ≤ 48, has q_k = 1, and all earlier guards are true. Up to that point
each step increments the state counter, so the counter is k. Later guarded updates
fix that state, proving equality with the 48-step result. Every update denominator
d*(k+1) is positive. This is the loop argument of `R01_ReducedTaylorLoop`.

At that first stop, the exact Taylor partial sum P_k is at most exp(t).
Mathlib's `Real.exp_bound'` with n = k+1 bounds the scaled remaining tail by
(S*t^k/k!)*t*(k+2)/(k+1)^2 ≤ 2*q_k*t < 1. Consequently
L_k/S ≤ exp(t) ≤ (U_k+1)/S. This also proves order of the reduced interval
and its lower bound S, including when some rounded lower term is zero.

At x = 0 the program returns (S,S), enclosing exp(0) = 1. At x ≤ -960*S,
the inequality exp(1) > 2 gives exp(960) > S, hence
0 < exp(x/S) ≤ exp(-960) < 1/S. The returned (0,1) therefore works.
Otherwise a = |x| > 0. Use the reduced Taylor enclosure just obtained. If x < 0,
take its outward reciprocal; its endpoints before reciprocation are at least S > 0,
and exp(-t) = 1/exp(t). If x > 0, retain the enclosure of exp(t). Induction on
the r directed squares preserves ordered nonnegative endpoints and encloses
exp(2^j*t) or exp(-2^j*t) after j steps. At j = r this is exp(x/S).
These cutoff and reconstruction arguments are `R01_ExpReconstruction`.

For an ordered interval, exp is monotone on the exact real endpoints. Its value at
any enclosed x lies above the lower endpoint returned at l and below the upper
endpoint returned at u. This proves the endpoint evaluator sound and ordered; the
singleton branch follows from point soundness. No monotonicity of rounded outputs
is needed. If the sign test returns 1, x ≥ l/S > 0; if it returns -1,
x ≤ u/S < 0. The branches cannot return any other integer.

Finally induct on the expression. A variable uses its supplied enclosure; since S > 0,
that enclosure also implies its endpoints are ordered. A constant uses decoder
soundness. Every remaining constructor uses the corresponding primitive result on
the inductively ordered enclosing child intervals. All expression recursion and
squaring recursion is finite, and the first-stop argument justifies the Taylor
totalization. This proves the entire record without assuming any concrete certificate
test succeeds. The actual finite sign computations remain a separate obligation. -/
theorem correct : Correct := by
  have arithmetic := arithmetic_correct
  have reconstruction := expReconstruction_correct
  have reduced : ∀ a : ℕ, 0 < a →
      scale ≤ (reducedTaylorInterval a (reductionDenominator a)).1 ∧
      (reducedTaylorInterval a (reductionDenominator a)).Ordered ∧
      (reducedTaylorInterval a (reductionDenominator a)).Encloses
        (Real.exp ((a : ℝ) / (reductionDenominator a : ℝ))) := by
    intro a ha
    exact (reducedTaylorLoop_correct a ha).2.2.2.2.2.2.2
  have point : ∀ x : ℤ,
      0 ≤ (expAt x).1 ∧ (expAt x).Ordered ∧
        (expAt x).Encloses (Real.exp ((x : ℝ) / (scale : ℝ))) := by
    intro x
    by_cases hx : x = 0
    · subst x
      simpa only [Int.cast_zero, zero_div] using reconstruction.zero.2
    by_cases hcut : x ≤ -(bits : ℤ) * scale
    · exact (reconstruction.cutoff x hcut).2.2.2
    have ha : 0 < x.natAbs := Int.natAbs_pos.mpr hx
    obtain ⟨hlo, hord, henc⟩ := reduced x.natAbs ha
    have henc' : (reducedTaylorInterval x.natAbs
        (reductionDenominator x.natAbs)).Encloses
        (Real.exp ((x.natAbs : ℝ) /
          ((scale : ℝ) * (2 : ℝ) ^ reductionSteps x.natAbs))) := by
      simpa only [reductionDenominator, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using henc
    have h := reconstruction.reconstruct x (reductionSteps x.natAbs)
      (reducedTaylorInterval x.natAbs (reductionDenominator x.natAbs)) hx hlo hord henc'
    simpa only [expAt, ite_eq_right hx, ite_eq_right hcut] using h.2.2
  have endpoints : ∀ X : ScaledInterval, X.Ordered →
      0 ≤ (expInterval X).1 ∧ (expInterval X).Ordered ∧
        ∀ x : ℝ, X.Encloses x → (expInterval X).Encloses (Real.exp x) := by
    intro X hX
    obtain ⟨hord, henc, hnonneg⟩ :=
      reconstruction.endpoints expAt (fun j ↦ (point j).2) X hX
    exact ⟨hnonneg (fun j ↦ (point j).1), hord, henc⟩
  refine
    { rounded_division := arithmetic.rounded_division
      dyadic_sound := arithmetic.dyadic_sound
      add_sound := arithmetic.add_sound
      neg_sound := arithmetic.neg_sound
      sub_sound := arithmetic.sub_sound
      mul_sound := arithmetic.mul_sound
      reciprocal_sound := arithmetic.reciprocal_sound
      square_sound := arithmetic.square_sound
      taylor_terminates := ?_
      reduced_taylor_sound := reduced
      cutoff_small := fun x hx ↦
        ⟨(reconstruction.cutoff x hx).2.1, (reconstruction.cutoff x hx).2.2.1⟩
      expAt_sound := point
      expInterval_sound := endpoints
      strictSign_sound := arithmetic.strictSign_sound
      expression_sound := ?_ }
  · intro a ha
    obtain ⟨hd, _, _, _, _, _, hstop, _⟩ := reducedTaylorLoop_correct a ha
    obtain ⟨k, hk, hk48, hq, hbefore, hiter, hstate, _⟩ := hstop
    refine ⟨hd, k, hk, hk48, ?_, ?_, ?_, ?_⟩
    · simp only [hiter, min_self]
    · simpa only [hiter, min_self] using hq
    · intro j hj
      simpa only [hiter, min_eq_left (Nat.le_of_lt hj)] using hbefore j hj
    · simpa only [hiter, min_self] using hstate
  · intro e values boxes hboxes
    induction e with
    | dyadic p => exact arithmetic.dyadic_sound p
    | var i =>
        exact ⟨(arithmetic.ordered_iff_exists (boxes i)).mpr ⟨values i, hboxes i⟩,
          hboxes i⟩
    | add e f he hf =>
        obtain ⟨hord, henc⟩ := arithmetic.add_sound _ _ he.1 hf.1
        exact ⟨hord, henc _ _ he.2 hf.2⟩
    | neg e he =>
        obtain ⟨hord, henc⟩ := arithmetic.neg_sound _ he.1
        exact ⟨hord, henc _ he.2⟩
    | sub e f he hf =>
        obtain ⟨hord, henc⟩ := arithmetic.sub_sound _ _ he.1 hf.1
        exact ⟨hord, henc _ _ he.2 hf.2⟩
    | mul e f he hf =>
        obtain ⟨hord, henc⟩ := arithmetic.mul_sound _ _ he.1 hf.1
        exact ⟨hord, henc _ _ he.2 hf.2⟩
    | exp e he =>
        obtain ⟨_, hord, henc⟩ := endpoints _ he.1
        exact ⟨hord, henc _ he.2⟩

end IntervalProgram

end Hilbert16.Certificate
