/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Fixed-scale intervals for the published certificate

The published interval method is specified in [Construction 3.4](https://arxiv.org/html/2611.37789v1#S3.Thmthm4).
The exact integer program follows the [upstream checker](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/blob/45c42d03ac134216ecc9f448831e73edfd129331/certificate/candidate/verify_template.py).

An interval uses integer endpoints at the denominator `2 ^ 960`. Order is a
separate predicate. Reversed endpoints denote the empty real interval and equal
endpoints denote a singleton. Dyadic input keeps both signed integer components.
-/

@[expose] public section

namespace Hilbert16.Certificate

/-- The independent checker's precision `BITS = 960`.
Source: `literature/source/verify_template.py`, line 12. -/
def bits : ℕ := 960

/-- The positive integer denominator `S = 1 << BITS = 2 ^ 960`.
Source: `literature/source/verify_template.py`, line 13. -/
def scale : ℤ := 2 ^ bits

/-- An arbitrary pair of integer endpoints, without an order constraint.
Source: `literature/source/verify_template.py`, module docstring, line 4. -/
abbrev ScaledInterval := ℤ × ℤ

/-- Real interpretation of the checker's interval `[lo, hi]` as `[lo / S, hi / S]`.
Source: `literature/source/verify_template.py`, module docstring, line 4. -/
noncomputable def ScaledInterval.toSet (I : ScaledInterval) : Set ℝ :=
  Set.Icc ((I.1 : ℝ) / (scale : ℝ)) ((I.2 : ℝ) / (scale : ℝ))

/-- An interval encloses a real number exactly when it belongs to its real interpretation.
Source: `literature/source/verify_template.py`, module docstring, line 4. -/
def ScaledInterval.Encloses (I : ScaledInterval) (x : ℝ) : Prop :=
  x ∈ I.toSet

/-- The lower integer endpoint is at most the upper endpoint.
Source: the ordered interval interpretation in `literature/source/verify_template.py`, line 4;
this is a separate predicate rather than a restriction on the raw endpoint data. -/
def ScaledInterval.Ordered (I : ScaledInterval) : Prop :=
  I.1 ≤ I.2

/-- Exact real meaning of a dyadic input `[m, e]`, allowing negative mantissas and exponents.
Source: `literature/source/verify_template.py`, lines 3–4 and 21–28. This is the input value,
before rounding to integer endpoints at the fixed scale. -/
noncomputable def dyadicValue (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ) * (2 : ℝ) ^ p.2

end Hilbert16.Certificate
