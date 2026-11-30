/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.ScaledInterval
public import Mathlib.Data.Nat.Size

/-!
# Integer interval evaluator for the independent certificate

Source: `literature/source/verify_template.py`, lines 17–89;
DAG node `D_R01_IntervalProgram`.

These are the checker's integer formulas at the fixed scale `2 ^ 960`. Integer division
uses `Int.ediv`, which agrees with Python floor division for positive denominators.
All formulas are total on their displayed data types. The enclosure theorems impose
ordered endpoints and, where required, positive denominators or nonnegative endpoints.

The source's Taylor `while` loop is represented by 48 guarded updates, exposing its full
state for subsequent invariants. The proof that the first halted state is reached within
48 updates, and that this gives the same output as the source, belongs to the existing
node `R01_ReducedTaylorLoop`. No analytic enclosure or loop equivalence is asserted here.
The returned `none` in `strictSign` represents rejection by the source's sign test.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Upward directed division for a positive denominator, with a total integer formula.
Source: `literature/source/verify_template.py`, lines 17–18. -/
def ceilDiv (n d : ℤ) : ℤ :=
  -((-n) / d)

/-- Decode the signed dyadic pair `(m, e)` into outward-rounded endpoints at `scale`.
Source: `literature/source/verify_template.py`, lines 21–28. Lean's input type enforces
the source's integer check. Natural exponents occur only after the corresponding sign test. -/
def dyadic (p : ℤ × ℤ) : ScaledInterval :=
  let j := p.2 + (bits : ℤ)
  if 0 ≤ j then
    let v := p.1 * (2 : ℤ) ^ j.toNat
    (v, v)
  else
    let d := (2 : ℤ) ^ (-j).toNat
    (p.1 / d, ceilDiv p.1 d)

/-- Endpointwise interval addition.
Source: `literature/source/verify_template.py`, lines 31–32. -/
def add (X Y : ScaledInterval) : ScaledInterval :=
  (X.1 + Y.1, X.2 + Y.2)

/-- Interval negation reverses the endpoints.
Source: `literature/source/verify_template.py`, lines 35–36. -/
def neg (X : ScaledInterval) : ScaledInterval :=
  (-X.2, -X.1)

/-- Interval subtraction is addition of the negated second interval.
Source: `literature/source/verify_template.py`, lines 39–40. -/
def sub (X Y : ScaledInterval) : ScaledInterval :=
  add X (neg Y)

/-- Take all four corner products, then round outwards after dividing by `scale`.
Source: `literature/source/verify_template.py`, lines 43–45. -/
def mul (X Y : ScaledInterval) : ScaledInterval :=
  let a := X.1 * Y.1
  let b := X.1 * Y.2
  let c := X.2 * Y.1
  let d := X.2 * Y.2
  (min (min a b) (min c d) / scale, ceilDiv (max (max a b) (max c d)) scale)

/-- Directed reciprocal, whose enclosure theorem requires `0 < X.1 ≤ X.2`.
Source: `literature/source/verify_template.py`, lines 71–72. -/
def reciprocal (X : ScaledInterval) : ScaledInterval :=
  (scale ^ 2 / X.2, ceilDiv (scale ^ 2) X.1)

/-- Directed squaring, whose enclosure theorem requires `0 ≤ X.1 ≤ X.2`.
Source: `literature/source/verify_template.py`, lines 73–74. -/
def square (X : ScaledInterval) : ScaledInterval :=
  (X.1 ^ 2 / scale, ceilDiv (X.2 ^ 2) scale)

/-- The five mutable variables of the source's reduced Taylor loop.
Source: `literature/source/verify_template.py`, lines 60–67. -/
structure TaylorState where
  /-- Number of positive-degree terms already included (`k` in source line 61). -/
  k : ℕ
  /-- Lower bound for the last scaled term (`term_lo` in source lines 60 and 64). -/
  termLo : ℤ
  /-- Upper bound for the last scaled term (`term_hi` in source lines 60 and 65). -/
  termHi : ℤ
  /-- Lower bound for the scaled partial sum (`lo` in source lines 60 and 66). -/
  lo : ℤ
  /-- Upper bound for the scaled partial sum (`hi` in source lines 60 and 67). -/
  hi : ℤ
  deriving DecidableEq, Repr

/-- Initial state: the constant Taylor term and both partial sums are `scale`.
Source: `literature/source/verify_template.py`, lines 60–61. -/
def taylorInitial : TaylorState :=
  ⟨0, scale, scale, scale, scale⟩

/-- One guarded Taylor update. A halted state stays fixed; otherwise both new terms use
the old terms, and the sums include those new terms.
Source: `literature/source/verify_template.py`, lines 62–67. The denominator hypothesis
`0 < d` belongs to the subsequent soundness theorem, not to these raw data. -/
def taylorStep (a : ℕ) (d : ℤ) (s : TaylorState) : TaylorState :=
  if s.termHi ≤ 1 then s
  else
    let k := s.k + 1
    let p := s.termLo * (a : ℤ) / (d * (k : ℤ))
    let q := ceilDiv (s.termHi * (a : ℤ)) (d * (k : ℤ))
    ⟨k, p, q, s.lo + p, s.hi + q⟩

/-- A specified number of guarded updates, retaining the halted state if reached.
Source: `literature/source/verify_template.py`, lines 60–67; finite unfolding of its loop.
This function also exposes intermediate states for the subsequent loop invariants. -/
def taylorIterate (a : ℕ) (d : ℤ) : ℕ → TaylorState
  | 0 => taylorInitial
  | n + 1 => taylorStep a d (taylorIterate a d n)

/-- Totalized reduced loop with 48 guarded updates.
Source: `literature/source/verify_template.py`, lines 60–67; the finite bound is the
elaboration in DAG node `R01_ReducedTaylorLoop`, which must prove agreement with the
first halted state for the reduced arguments used by `expAt`. -/
def reducedTaylorState (a : ℕ) (d : ℤ) : TaylorState :=
  taylorIterate a d 48

/-- Add exactly one integer unit to the final upper partial sum for the tail allowance.
Source: `literature/source/verify_template.py`, lines 68–70. -/
def reducedTaylorInterval (a : ℕ) (d : ℤ) : ScaledInterval :=
  let s := reducedTaylorState a d
  (s.lo, s.hi + 1)

/-- Binary range reduction `max(0, bit_length(a) - 940)`.
Source: `literature/source/verify_template.py`, lines 56–58. Natural subtraction truncates
at zero; `Nat.size (2 ^ j) = j + 1`, as required by Python's `bit_length`. -/
def reductionSteps (a : ℕ) : ℕ :=
  Nat.size a - (bits - 20)

/-- Denominator `S << r = S * 2 ^ r` of the reduced Taylor argument.
Source: `literature/source/verify_template.py`, line 59. -/
def reductionDenominator (a : ℕ) : ℤ :=
  scale * (2 : ℤ) ^ reductionSteps a

/-- Perform exactly `r` directed squares, including zero squares when `r = 0`.
Source: `literature/source/verify_template.py`, lines 73–74. -/
def squareIterate : ℕ → ScaledInterval → ScaledInterval
  | 0, X => X
  | r + 1, X => square (squareIterate r X)

/-- The source's point evaluator `exp_at`, with zero and inclusive cutoff branches first.
Source: `literature/source/verify_template.py`, lines 48–75. In the remaining branch,
negative arguments use the reciprocal before any squaring. -/
def expAt (x : ℤ) : ScaledInterval :=
  if x = 0 then (scale, scale)
  else if x ≤ -(bits : ℤ) * scale then (0, 1)
  else
    let a := x.natAbs
    let X := reducedTaylorInterval a (reductionDenominator a)
    let Y := if x < 0 then reciprocal X else X
    squareIterate (reductionSteps a) Y

/-- Evaluate a singleton once, or take the lower and upper outputs at the two endpoints.
Source: `literature/source/verify_template.py`, lines 78–81. -/
def expInterval (X : ScaledInterval) : ScaledInterval :=
  if X.1 = X.2 then expAt X.1
  else ((expAt X.1).1, (expAt X.2).2)

/-- A partial strict-sign test, retaining the source's positive-first branch order.
Source: `literature/source/verify_template.py`, lines 84–89. `none` is test rejection;
it does not assert that the enclosed value equals zero. -/
def strictSign (X : ScaledInterval) : Option ℤ :=
  if 0 < X.1 then some 1
  else if X.2 < 0 then some (-1)
  else none

end Hilbert16.Certificate.IntervalProgram
