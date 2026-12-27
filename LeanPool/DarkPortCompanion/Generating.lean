/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DarkPortCompanion.Closure

/-!
# Finite generating polynomials and derivative identities

Companion results by Joe Bolle with Kai (AI assistant),
Apache-2.0, helping the original proposer Fierthraix
(LeanPool issue #1545; Fierthraix/dark-port-log-convexity
v1.0.0, MIT, OpenAI Codex for Fierthraix), whose
generating-function bound `F'^2 <= F * F''` and detector
inequality are sourced to Hertz et al. (2026),
DOI 10.1007/s40509-026-00402-0.  No original code is copied
and the quantum-optical generating-function theorem is not
claimed.  Proved here are exact finite-polynomial
identities over `Rat`: derivative values at zero recover
the detector bound, the quadratic discriminant is detector
slack minus explicit correction terms, affine (loss)
substitution multiplies the discriminant by a square, and
derivative coefficients obey log-convexity only up to a
sharp factorial factor.
-/

namespace LeanPool.DarkPortCompanion

public section

/-! ## Finite sums and generating polynomials -/

/-- Finite sum of the first `N` terms, by recursion.  Lean
core has no finite-sum library in the form needed, and the
finite core of this companion needs nothing more. -/
@[expose] def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | N + 1 => sumTo f N + f N

/-- Truncated generating polynomial
`a 0 + a 1 x + ... + a (N-1) x^(N-1)`. -/
@[expose] def genEval (a : Nat → Rat) (N : Nat) (x : Rat) :
    Rat :=
  sumTo (fun k => a k * x ^ k) N

/-- Derivative coefficients: the coefficient sequence of
the formal derivative, `b k = (k+1) * a (k+1)`.  The cast
is through `Nat` multiplication by repeated addition in
the explicit cases below. -/
@[expose] def derivCoeff (a : Nat → Rat) (k : Nat) : Rat :=
  (k + 1 : Nat) * a (k + 1)

theorem sumTo_zero (f : Nat → Rat) : sumTo f 0 = 0 := rfl

theorem sumTo_succ (f : Nat → Rat) (N : Nat) :
    sumTo f (N + 1) = sumTo f N + f N := rfl

/-- Sums respect pointwise equality of summands, the
congruence every generating identity below uses. -/
theorem sumTo_congr {f g : Nat → Rat}
    (h : ∀ k, f k = g k) : ∀ N, sumTo f N = sumTo g N
  | 0 => rfl
  | N + 1 => by
      have ih := sumTo_congr h N
      unfold sumTo
      rw [ih, h N]

/-- Sums split over pointwise addition of summands:
generating polynomials of mixtures are mixtures of
generating polynomials. -/
theorem sumTo_add (f g : Nat → Rat) :
    ∀ N, sumTo (fun k => f k + g k) N
      = sumTo f N + sumTo g N
  | 0 => by unfold sumTo; grind
  | N + 1 => by
      have ih := sumTo_add f g N
      unfold sumTo
      grind

/-- Sums factor out a constant multiple. -/
theorem sumTo_scale (c : Rat) (f : Nat → Rat) :
    ∀ N, sumTo (fun k => c * f k) N = c * sumTo f N
  | 0 => by unfold sumTo; grind
  | N + 1 => by
      have ih := sumTo_scale c f N
      unfold sumTo
      grind

theorem genEval_zero_terms (a : Nat → Rat) (x : Rat) :
    genEval a 0 x = 0 := rfl

theorem genEval_succ (a : Nat → Rat) (N : Nat) (x : Rat) :
    genEval a (N + 1) x = genEval a N x + a N * x ^ N := rfl

theorem genEval_one_term (a : Nat → Rat) (x : Rat) :
    genEval a 1 x = a 0 := by
  rw [genEval_succ]
  unfold genEval sumTo
  grind

/-- Two-term generating polynomial is the linear truncation
`a 0 + a 1 x`. -/
theorem genEval_two_terms (a : Nat → Rat) (x : Rat) :
    genEval a 2 x = a 0 + a 1 * x := by
  rw [genEval_succ, genEval_one_term]
  grind

/-- At `x = 0` a nonempty generating polynomial returns the
zero-count coefficient, whatever the tail. -/
theorem genEval_at_zero (a : Nat → Rat) :
    ∀ N, genEval a (N + 1) 0 = a 0
  | 0 => genEval_one_term a 0
  | N + 1 => by
      have ih := genEval_at_zero a N
      rw [genEval_succ, ih]
      have hpow : (0 : Rat) ^ (N + 1) = 0 := by grind
      grind

/-- Generating polynomials add over coefficient mixtures. -/
theorem genEval_addSeq (a b : Nat → Rat) (N : Nat)
    (x : Rat) :
    genEval (addSeq a b) N x
      = genEval a N x + genEval b N x := by
  unfold genEval addSeq
  have h := sumTo_add (fun k => a k * x ^ k)
    (fun k => b k * x ^ k) N
  have hcong : sumTo (fun k => (a k + b k) * x ^ k) N
      = sumTo (fun k => a k * x ^ k + b k * x ^ k) N :=
    sumTo_congr (fun k => by grind) N
  grind

/-- Loss weighting coefficients is evaluating at the scaled
point: `genEval (eta^k a k) N x = genEval a N (eta x)`.
This is the finite identity behind the affine transmission
change, before any limit is taken. -/
theorem genEval_lossSeq (eta : Rat) (a : Nat → Rat)
    (N : Nat) (x : Rat) :
    genEval (lossSeq eta a) N x = genEval a N (eta * x) := by
  unfold genEval lossSeq
  apply sumTo_congr
  intro k
  have hpow := pow_mul_rat eta x k
  grind

/-- Finite geometric generating polynomial:
`(1 - r x) * (1 + r x + ... + (r x)^(N-1)) = 1 - (r x)^N`,
proved by induction.  The truncation error is exactly the
first omitted term. -/
theorem genEval_geom_mul (r x : Rat) :
    ∀ N, (1 - r * x) * genEval (fun k => r ^ k) N x
      = 1 - (r * x) ^ N
  | 0 => by unfold genEval sumTo; grind
  | N + 1 => by
      have ih := genEval_geom_mul r x N
      have hstep : genEval (fun k => r ^ k) (N + 1) x
          = genEval (fun k => r ^ k) N x + (r * x) ^ N := by
        rw [genEval_succ]
        have hpow := pow_mul_rat r x N
        grind
      have hpow : (r * x) ^ (N + 1) = (r * x) ^ N * (r * x) := by
        grind
      rw [hstep]
      grind

/-! ## Quadratic generating polynomial -/

/-- Quadratic generating polynomial `p0 + p1 x + p2 x^2`,
the truncation carrying exactly the detector triple. -/
@[expose] def quad (p0 p1 p2 x : Rat) : Rat :=
  p0 + p1 * x + p2 * (x * x)

/-- Formal derivative of the quadratic. -/
@[expose] def quadDeriv (_p0 p1 p2 x : Rat) : Rat :=
  p1 + 2 * p2 * x

/-- Formal second derivative of the quadratic, constant. -/
@[expose] def quadSecond (_p0 _p1 p2 _x : Rat) : Rat :=
  2 * p2

theorem genEval_three_terms (a : Nat → Rat) (x : Rat) :
    genEval a 3 x = quad (a 0) (a 1) (a 2) x := by
  rw [genEval_succ, genEval_two_terms]
  unfold quad
  grind

theorem quad_at_zero (p0 p1 p2 : Rat) :
    quad p0 p1 p2 0 = p0 := by
  unfold quad; grind

theorem quadDeriv_at_zero (p0 p1 p2 : Rat) :
    quadDeriv p0 p1 p2 0 = p1 := by
  unfold quadDeriv; grind

theorem quadSecond_at_zero (p0 p1 p2 : Rat) :
    quadSecond p0 p1 p2 0 = 2 * p2 := by
  unfold quadSecond; grind

/-- Main result: at `x = 0` the generating-function
inequality `F'^2 <= F * F''` for the quadratic truncation
is exactly the detector bound `p1^2 <= 2 p0 p2` of
Fierthraix (issue #1545), equation (B8) of Hertz et al.,
DOI 10.1007/s40509-026-00402-0.  The detector bound is the
value at zero of the discriminant studied next; it is
assumed or refuted here, never derived from physics. -/
theorem quad_deriv_detector_iff (p0 p1 p2 : Rat) :
    quadDeriv p0 p1 p2 0 * quadDeriv p0 p1 p2 0
        ≤ quad p0 p1 p2 0 * quadSecond p0 p1 p2 0
      ↔ DetectorBound p0 p1 p2 := by
  rw [quad_at_zero, quadDeriv_at_zero, quadSecond_at_zero]
  unfold DetectorBound
  constructor <;> intro h <;> grind

/-- Exact quadratic discriminant identity:
`F F'' - F'^2 = slack - 2 p1 p2 x - 2 p2^2 x^2`.
Detector slack is spent linearly and quadratically as
`x` moves away from zero; no approximation is involved. -/
theorem quad_discriminant_identity (p0 p1 p2 x : Rat) :
    quad p0 p1 p2 x * quadSecond p0 p1 p2 x
        - quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
      = detectorSlack p0 p1 p2 - 2 * p1 * p2 * x
        - 2 * (p2 * p2) * (x * x) := by
  unfold quad quadDeriv quadSecond detectorSlack
  grind

/-- Main result: for nonnegative coefficients obeying the
detector bound, the quadratic discriminant is nonnegative
on the interval where `x <= 0` and `p1 + p2 * x >= 0`:
there `F'^2 <= F F''`, with discriminant at least the
detector slack.  The correction terms in the identity
factor as `-2 p2 x (p1 + p2 x)`, nonnegative exactly on
that interval.  This finite sign result is a companion
to, not a reproof of, the interval bound in the original
proposal; outside the interval it fails, as the next
theorems show. -/
theorem quad_discriminant_sign {p0 p1 p2 x : Rat}
    (h2 : 0 ≤ p2) (hx : x ≤ 0) (hxp : 0 ≤ p1 + p2 * x)
    (h : DetectorBound p0 p1 p2) :
    quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
      ≤ quad p0 p1 p2 x * quadSecond p0 p1 p2 x
    ∧ quad p0 p1 p2 x * quadSecond p0 p1 p2 x
        - quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
      = detectorSlack p0 p1 p2 - 2 * p1 * p2 * x
        - 2 * (p2 * p2) * (x * x) := by
  refine ⟨?_, quad_discriminant_identity p0 p1 p2 x⟩
  have hid := quad_discriminant_identity p0 p1 p2 x
  have hslack : 0 ≤ detectorSlack p0 p1 p2 :=
    detectorBound_iff_slack_nonneg.mp h
  have hcorr : 0 ≤ - (2 * p1 * p2 * x)
      - 2 * (p2 * p2) * (x * x) := by
    have hprod : 0 ≤ (2 * p2) * (-x) * (p1 + p2 * x) := by
      apply Rat.mul_nonneg _ hxp
      apply Rat.mul_nonneg _ (by grind)
      grind
    grind
  grind

/-- The sign interval is essential on the negative side
too: the saturating triple `(1, 2, 2)` violates the
derivative bound at `x = -10`, far outside the interval
`p1 + p2 x >= 0`.  Quadratic truncation does not inherit
a half-line bound. -/
theorem quad_discriminant_fails_far_negative :
    DetectorBound 1 2 2
      ∧ ¬ (quadDeriv 1 2 2 (-10) * quadDeriv 1 2 2 (-10)
          ≤ quad 1 2 2 (-10) * quadSecond 1 2 2 (-10)) := by
  refine ⟨detector_constant_two_sharp.1, ?_⟩
  unfold quad quadDeriv quadSecond
  grind

/-- The discriminant bound fails in general at `x = 1`:
the saturating triple `(1, 2, 2)` has `F(1) = 5`,
`F'(1) = 6`, `F''(1) = 4`, and `36 > 20`.  Interval
restrictions in generating-function bounds are therefore
essential, not cosmetic. -/
theorem quad_discriminant_fails_at_one :
    DetectorBound 1 2 2
      ∧ quad 1 2 2 1 = 5
      ∧ quadDeriv 1 2 2 1 = 6
      ∧ quadSecond 1 2 2 1 = 4
      ∧ ¬ (quadDeriv 1 2 2 1 * quadDeriv 1 2 2 1
          ≤ quad 1 2 2 1 * quadSecond 1 2 2 1) := by
  refine ⟨detector_constant_two_sharp.1, by unfold quad; grind,
    by unfold quadDeriv; grind, by unfold quadSecond; grind,
    by unfold quad quadDeriv quadSecond; grind⟩

/-- Values at `x = 1` are the factorial moments of the
truncated distribution: total weight, mean numerator, and
second factorial moment numerator. -/
theorem quad_moments_at_one (p0 p1 p2 : Rat) :
    quad p0 p1 p2 1 = p0 + p1 + p2
      ∧ quadDeriv p0 p1 p2 1 = p1 + 2 * p2
      ∧ quadSecond p0 p1 p2 1 = 2 * p2 := by
  unfold quad quadDeriv quadSecond
  refine ⟨by grind, by grind, by grind⟩

/-- Variance identity for the normalized quadratic:
variance numerator is
`F''(1) + F'(1) - F'(1)^2`, stated as exact algebra. -/
theorem quad_variance_identity {p0 p1 p2 : Rat} :
    (p1 + 4 * p2) - (p1 + 2 * p2) * (p1 + 2 * p2)
      = quadSecond p0 p1 p2 1 + quadDeriv p0 p1 p2 1
        - quadDeriv p0 p1 p2 1 * quadDeriv p0 p1 p2 1 := by
  unfold quadDeriv quadSecond
  grind

/-! ## Affine substitution and loss -/

/-- Affine substitution multiplies the quadratic
discriminant by the square of the slope: for
`G(x) = F(alpha + beta x)`, `G G'' - G'^2` is
`beta^2` times the discriminant of `F` at `alpha + beta x`.
Loss, which substitutes an affine transmission argument,
therefore transports the discriminant sign exactly. -/
theorem quad_affine_discriminant (p0 p1 p2 alpha beta x :
    Rat) :
    quad p0 p1 p2 (alpha + beta * x)
        * ((beta * beta) * quadSecond p0 p1 p2 (alpha + beta * x))
      - (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
        * (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
      = (beta * beta)
        * (quad p0 p1 p2 (alpha + beta * x)
            * quadSecond p0 p1 p2 (alpha + beta * x)
          - quadDeriv p0 p1 p2 (alpha + beta * x)
            * quadDeriv p0 p1 p2 (alpha + beta * x)) := by
  grind

/-- Main result: affine substitution preserves the
derivative bound wherever it holds.  If `F'^2 <= F F''` at
`alpha + beta x`, then the substituted polynomial
`G(x) = F(alpha + beta x)` satisfies `G'^2 <= G G''` at
`x`, for every offset and slope.  This is the finite
algebraic core of passing log-convexity through the affine
transmission change in the original loss argument of
Fierthraix (issue #1545) and Hertz et al.,
DOI 10.1007/s40509-026-00402-0; the limit step there is
not reproduced. -/
theorem affine_substitution_preserves_deriv_bound
    {p0 p1 p2 alpha beta x : Rat}
    (h : quadDeriv p0 p1 p2 (alpha + beta * x)
          * quadDeriv p0 p1 p2 (alpha + beta * x)
        ≤ quad p0 p1 p2 (alpha + beta * x)
          * quadSecond p0 p1 p2 (alpha + beta * x)) :
    (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
        * (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
      ≤ quad p0 p1 p2 (alpha + beta * x)
        * ((beta * beta)
          * quadSecond p0 p1 p2 (alpha + beta * x)) := by
  have hmul := Rat.mul_le_mul_of_nonneg_left h
    (sq_nonneg beta)
  grind

/-- Loss form: substituting `(1 - eta) + eta x`, the
transmission argument, preserves the derivative bound at
every point where the original bound holds at the
substituted argument.  At `x = 1` the substituted argument
is `1`, so the bound at the normalization point transports
to itself under every loss factor. -/
theorem loss_substitution_preserves {p0 p1 p2 eta x : Rat}
    (h : quadDeriv p0 p1 p2 ((1 - eta) + eta * x)
          * quadDeriv p0 p1 p2 ((1 - eta) + eta * x)
        ≤ quad p0 p1 p2 ((1 - eta) + eta * x)
          * quadSecond p0 p1 p2 ((1 - eta) + eta * x)) :
    (eta * quadDeriv p0 p1 p2 ((1 - eta) + eta * x))
        * (eta * quadDeriv p0 p1 p2 ((1 - eta) + eta * x))
      ≤ quad p0 p1 p2 ((1 - eta) + eta * x)
        * ((eta * eta)
          * quadSecond p0 p1 p2 ((1 - eta) + eta * x)) :=
  affine_substitution_preserves_deriv_bound h

theorem loss_argument_at_one (eta : Rat) :
    (1 - eta) + eta * 1 = 1 := by grind

/-- Coefficients of the loss-substituted quadratic,
expanded: `F((1-eta) + eta x)` has constant term
`p0 + (1-eta) p1 + (1-eta)^2 p2`, the binomial thinning
of the zero-count weight.  Stated as the value identity
that defines it. -/
theorem quad_loss_constant_term (p0 p1 p2 eta : Rat) :
    quad p0 p1 p2 (1 - eta)
      = p0 + (1 - eta) * p1
        + ((1 - eta) * (1 - eta)) * p2 := by
  unfold quad
  grind

/-! ## Cubic truncation and derivative coefficients -/

/-- Cubic generating polynomial, carrying one more
coefficient than the detector triple. -/
@[expose] def cubic (p0 p1 p2 p3 x : Rat) : Rat :=
  p0 + p1 * x + p2 * (x * x) + p3 * (x * x * x)

/-- Formal derivative of the cubic. -/
@[expose] def cubicDeriv (_p0 p1 p2 p3 x : Rat) : Rat :=
  p1 + 2 * p2 * x + 3 * p3 * (x * x)

/-- Formal second derivative of the cubic. -/
@[expose] def cubicSecond (_p0 _p1 p2 p3 x : Rat) : Rat :=
  2 * p2 + 6 * p3 * x

theorem genEval_four_terms (a : Nat → Rat) (x : Rat) :
    genEval a 4 x = cubic (a 0) (a 1) (a 2) (a 3) x := by
  rw [genEval_succ, genEval_three_terms]
  unfold cubic quad
  grind

/-- Exact cubic discriminant identity.  The new terms are
the stride cross term `6 p0 p3 - 2 p1 p2` at order `x`
and negative higher terms; unlike the quadratic, the
cubic discriminant is not sign-controlled on the negative
half-line by the detector bound alone. -/
theorem cubic_discriminant_identity (p0 p1 p2 p3 x : Rat) :
    cubic p0 p1 p2 p3 x * cubicSecond p0 p1 p2 p3 x
        - cubicDeriv p0 p1 p2 p3 x
          * cubicDeriv p0 p1 p2 p3 x
      = detectorSlack p0 p1 p2
        + (6 * p0 * p3 - 2 * p1 * p2) * x
        - 2 * (p2 * p2) * (x * x)
        - 4 * p2 * p3 * (x * x * x)
        - 3 * (p3 * p3) * (x * x * x * x) := by
  unfold cubic cubicDeriv cubicSecond detectorSlack
  grind

/-- The cubic discriminant at zero is again detector
slack: higher coefficients do not enter the value at zero. -/
theorem cubic_discriminant_at_zero (p0 p1 p2 p3 : Rat) :
    cubic p0 p1 p2 p3 0 * cubicSecond p0 p1 p2 p3 0
        - cubicDeriv p0 p1 p2 p3 0
          * cubicDeriv p0 p1 p2 p3 0
      = detectorSlack p0 p1 p2 := by
  have h := cubic_discriminant_identity p0 p1 p2 p3 0
  grind

/-- Stride cross inequality for a positive log-convex
quadruple: `p1 p2 <= p0 p3`.  Ratios increase, so the
inner product is dominated by the outer product; this
controls the cubic discriminant's linear coefficient. -/
theorem logConvex_stride_cross {p0 p1 p2 p3 : Rat}
    (h1 : 0 < p1) (h2 : 0 < p2)
    (ha : p1 * p1 ≤ p0 * p2) (hb : p2 * p2 ≤ p1 * p3) :
    p1 * p2 ≤ p0 * p3 := by
  have hprod := mul_le_mul_nonneg ha hb (sq_nonneg _)
    (sq_nonneg _)
  apply le_of_mul_le_mul_pos (c := p1 * p2)
  · exact Rat.mul_pos h1 h2
  · grind

/-- Hence the cubic discriminant's linear coefficient is
at least `4 p0 p3` for a positive log-convex quadruple:
the cross term helps on the positive half-line and hurts
on the negative one, which is why the quadratic sign
result does not extend verbatim. -/
theorem cubic_linear_coeff_ge {p0 p1 p2 p3 : Rat}
    (h1 : 0 < p1) (h2 : 0 < p2)
    (ha : p1 * p1 ≤ p0 * p2) (hb : p2 * p2 ≤ p1 * p3) :
    4 * p0 * p3 ≤ 6 * p0 * p3 - 2 * p1 * p2 := by
  have hcross := logConvex_stride_cross h1 h2 ha hb
  grind

/-- Cubic sign fence: the constant-coefficient cubic
`1 + x + x^2 + x^3`, whose coefficients are log-convex,
violates the derivative bound at `x = -1`.  Finite
truncation order matters to where the bound can hold. -/
theorem cubic_discriminant_fails_at_neg_one :
    ¬ (cubicDeriv 1 1 1 1 (-1) * cubicDeriv 1 1 1 1 (-1)
        ≤ cubic 1 1 1 1 (-1) * cubicSecond 1 1 1 1 (-1)) := by
  unfold cubic cubicDeriv cubicSecond
  grind

theorem derivCoeff_zero (a : Nat → Rat) :
    derivCoeff a 0 = a 1 := by
  unfold derivCoeff
  grind

theorem derivCoeff_one (a : Nat → Rat) :
    derivCoeff a 1 = 2 * a 2 := by
  unfold derivCoeff
  grind

theorem derivCoeff_two (a : Nat → Rat) :
    derivCoeff a 2 = 3 * a 3 := by
  unfold derivCoeff
  grind

/-- Main result: derivative coefficients obey log-convexity
only up to the sharp factorial factor `4/3` at the first
triple.  From `a2^2 <= a1 a3` follows
`(2 a2)^2 <= (4/3) (a1) (3 a3)`, and the constant
sequence, whose derivative coefficients are `1, 2, 3`,
shows `4/3` cannot be lowered.  Differentiating a
generating polynomial therefore does not preserve plain
log-convexity of coefficients. -/
theorem derivative_coeff_factor_sharp {a : Nat → Rat}
    (h : LogConvex a) :
    derivCoeff a 1 * derivCoeff a 1
        ≤ (4 / 3) * derivCoeff a 0 * derivCoeff a 2
      ∧ derivCoeff (fun _ => 1) 1
          * derivCoeff (fun _ => 1) 1
        = (4 / 3) * derivCoeff (fun _ => 1) 0
          * derivCoeff (fun _ => 1) 2
      ∧ ∀ C : Rat, C < 4 / 3 →
          ¬ (derivCoeff (fun _ => 1) 1
              * derivCoeff (fun _ => 1) 1
            ≤ C * derivCoeff (fun _ => 1) 0
              * derivCoeff (fun _ => 1) 2) := by
  have h1 := h 1
  rw [derivCoeff_zero, derivCoeff_one, derivCoeff_two,
    derivCoeff_zero (fun _ => 1), derivCoeff_one (fun _ => 1),
    derivCoeff_two (fun _ => 1)]
  refine ⟨by grind, by grind, ?_⟩
  intro C hC hle
  grind

/-- The same factorial factor at every shifted triple:
`(2 a (m+2))^2 <= (4/3) a (m+1) (3 a (m+3))` whenever the
sequence is log-convex at `m + 1`. -/
theorem derivative_coeff_factor_shift {a : Nat → Rat}
    (h : LogConvex a) (m : Nat) :
    (2 * a (m + 2)) * (2 * a (m + 2))
      ≤ (4 / 3) * a (m + 1) * (3 * a (m + 3)) := by
  have h1 := h (m + 1)
  have e1 : m + 1 + 1 = m + 2 := by grind
  have e2 : m + 1 + 2 = m + 3 := by grind
  rw [e1, e2] at h1
  grind

/-- Derivative coefficients of a geometric sequence are
again geometric up to the factorial weights: explicitly,
`derivCoeff (geomSeq c r) k = (k+1) * c * r^(k+1)`. -/
theorem derivCoeff_geomSeq (c r : Rat) (k : Nat) :
    derivCoeff (geomSeq c r) k
      = (k + 1 : Nat) * (c * r ^ (k + 1)) := by
  unfold derivCoeff geomSeq
  grind

/-- Sum rule for quadratic derivatives: differentiating a
mixture of quadratics mixes the derivatives. -/
theorem quadDeriv_add (a0 a1 a2 b0 b1 b2 x : Rat) :
    quadDeriv (a0 + b0) (a1 + b1) (a2 + b2) x
      = quadDeriv a0 a1 a2 x + quadDeriv b0 b1 b2 x := by
  unfold quadDeriv
  grind

/-- A monic factorable quadratic `(x - a)(x - b)` has
detector slack plus `a^2 + b^2` equal to zero: it obeys
the detector bound only when both roots vanish.  Real-root
factorability and the detector region meet only at the
zero polynomial's triple, a finite shadow of log-convexity
excluding sign-changing generating polynomials. -/
theorem quad_factor_slack (a b : Rat) :
    detectorSlack (a * b) (-(a + b)) 1
      + (a * a + b * b) = 0 := by
  unfold detectorSlack
  have e1 : (a + b) * (a + b)
      = a * a + 2 * (a * b) + b * b := by grind
  have e3 : (-(a + b)) * (-(a + b))
      = (a + b) * (a + b) := by grind
  rw [e3, e1]
  grind

theorem quad_factor_detector_iff (a b : Rat) :
    DetectorBound (a * b) (-(a + b)) 1 ↔ a = 0 ∧ b = 0 := by
  have hfactor := quad_factor_slack a b
  rw [detectorBound_iff_slack_nonneg]
  constructor
  · intro h
    have ha2 := sq_nonneg a
    have hb2 := sq_nonneg b
    constructor
    · by_cases ha : a = 0
      · exact ha
      · exfalso
        have hpos := sq_pos_of_ne ha
        grind
    · by_cases hb : b = 0
      · exact hb
      · exfalso
        have hpos := sq_pos_of_ne hb
        grind
  · intro h
    rcases h with ⟨rfl, rfl⟩
    grind

end

end LeanPool.DarkPortCompanion
