/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Run
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Twin

/-! Shared speed parameters. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

/-- The radix parameter `2 ^ (10000 * M - 1)`. -/
@[oom_hint] def radixD (M : ℕ) := 2 ^ (⌜10000⌝ * M - 1)

/-- Interface lengths at one height:
b short arity, d its log, w child width, v incoming width (4 times parent). -/
structure Focus (c : Scale) where
  /-- The length `d`, a power of two between `c.s` and `c.h`. -/
  d : ℕ
  /-- The short arity `b`, equal to `2 ^ d`. -/
  b : ℕ
  /-- The child width `w`, equal to `d` times a fixed power of `c.s`. -/
  w : ℕ
  /-- The incoming width `v`, equal to `4 * (radixD c.M * w)`. -/
  v : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  /-- The binary logarithm of `d`. -/
  bits : ℕ
  binary : d = 2 ^ bits
  b_eq : b = 2 ^ d
  w_eq : w = d * c.s ^ ⌜104⌝
  v_eq : v = 4 * (radixD c.M * w)

attribute [oom_hint] Focus.d_low Focus.d_top Focus.b_eq Focus.w_eq Focus.v_eq

/-- Geometry layout numbers: contact radius M, catalyst multiplier factor. -/
structure Layout (c : Scale) where
  /-- The contact radius `M`, between `1` and `c.r0`. -/
  M : ℕ
  /-- The catalyst multiplier factor, a power of two between `1` and `c.r0`. -/
  factor : ℕ
  M_pos : M ≥ 1
  M_le : M ≤ c.r0
  factor_pos : factor ≥ 1
  factor_le : factor ≤ c.r0
  /-- The binary logarithm of `factor`. -/
  bits : ℕ
  binary : factor = 2 ^ bits

attribute [oom_hint] Layout.M_pos Layout.M_le Layout.factor_pos Layout.factor_le

attribute [oom_hint] Layout.binary Focus.binary

variable {c : Scale}

/-- One recursive call worth of volume; b words of width w. -/
@[oom_hint] def Focus.hop (f : Focus c) := f.b * f.w

/-- The capacity of a layout for a focus, `l.factor * f.hop`. -/
@[oom_hint] def Layout.capacity (l : Layout c) (f : Focus c) := l.factor * f.hop

/-- The number `r0 ^ 100000`. -/
@[oom_hint] def slots (c : Scale) := c.r0 ^ ⌜100000⌝

/-- The guess size of a box, `f.hop * r0 ^ 1000000`. -/
@[oom_hint] def boxGuess (f : Focus c) := f.hop * c.r0 ^ ⌜1000000⌝

/-- The cost bound of a box, `f.hop * s ^ 8`. -/
@[oom_hint] def boxCost (f : Focus c) := f.hop * c.s ^ 8

/-- The score bound of a box, `f.hop * s`. -/
@[oom_hint] def boxScore (f : Focus c) := f.hop * c.s

/-- The toll, equal to `r0`. -/
@[oom_hint] def toll (c : Scale) := c.r0

/-- Public summary; m bounds counters and absolute exponent;
p bounds slots allowed. -/
@[ext] structure Score (m p : ℕ) where
  /-- The signed exponent of the score, bounded in absolute value by `m`. -/
  exp : Signed m
  /-- The room value of the score, a number at most `p`. -/
  room : Fin (p + 1)
  /-- A table of counters bounded by `m`, indexed by two Booleans. -/
  log : Bool → Bool → Fin (m + 1)

section
variable (m p : ℕ)
derive_bus Score m p
instance : Fintype (Score m p) := .ofFinite _
end

/-- The meter of logarithmic entries of a score. -/
@[wire_rule] def Score.meter {m p : ℕ} (s : Score m p) : Meter :=
  fun i j => (s.log i j).val

/-- The sum of all entries of a meter. -/
def ticks (t : Meter) := ∑ i, ∑ j, t i j

/-- Scores bounded by `boxScore f` and `slots c`. -/
@[oom_inline] abbrev BoxScore (f : Focus c) := Score (boxScore f) (slots c)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
