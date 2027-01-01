/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.FeedbackSpec

/-! # Specification of the speed property -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

/-- A tip: a Boolean side together with a coordinate in `Fin k`. -/
@[oom_inline] abbrev Tip (k : ℕ) := Bool × Fin k

namespace Scale

variable (c : Scale)

/-- Page split across terminal tips. -/
abbrev Partition := c.Page ≃ Tip c.k × Fin (c.P / c.q / c.T)

/-- A chosen partition obtained from an equivalence of types of equal cardinality. -/
def partition : c.Partition :=
  Fintype.equivOfCardEq (by oom)

/-- Time ticks, `Fin c.T`. -/
@[oom_inline] abbrev Tick := Fin c.T
/-- A setting together with a socket. -/
@[oom_inline] abbrev Input := c.Setting × c.Socket

/-- The number `T ^ 100000`. -/
@[oom_hint] def fastPublic := c.T ^ ⌜100000⌝
/-- The fast exponent budget, `E * s ^ 300`. -/
@[oom_hint] def fastExp := c.E * c.s ^ ⌜300⌝
/-- The fast cost budget, `fastExp / H`. -/
@[oom_hint] def fastCost := c.fastExp / c.H

/-- One fast instance: a signed exponent, a code for each lane and the ticks each lane reads. -/
@[ext] structure FastInst (b : ℕ) where
  /-- The signed exponent of the fast instance, bounded by `c.fastExp`. -/
  exponent : Signed c.fastExp
  /-- The `b`-bit code of each lane. -/
  code : Fin c.H → Bits b
  /-- The ticks that each lane reads. -/
  read : Fin c.H → Fin (c.T / c.H) → c.Tick

section
variable (b : ℕ)
derive_bus FastInst c b
instance : Fintype (c.FastInst b) := .ofFinite _
end

/-- A low-cost representation of a function of worker settings and socket bits,
with no Tag calls.

Small public controller given `a` bits. The controller can reject (zero contribution);
otherwise it gives an exponent and, per lane, a short code and a list of ticks.
Each lane does a checks-and-guesses computation using that code and those ticks'
settings and socket bits. Multiply results over lanes and weight by a power of two.
Sum over all controller bit strings. See `Fast.eval`. -/
structure Fast where
  /-- The number of controller bits, at most `c.fastPublic`. -/
  a : ℕ
  /-- The number of code bits per lane, at most `c.fastPublic`. -/
  b : ℕ
  a_le : a ≤ c.fastPublic
  b_le : b ≤ c.fastPublic
  /-- The optional fast instance selected by each controller bit string. -/
  inst : Bits a → Option (c.FastInst b)
  gates : Gates inst c.fastPublic
  /-- The rational local sum computed from a lane code and the inputs that the lane reads. -/
  localSum : Bits b × (Fin (c.T / c.H) → c.Input) → ℚ
  cheap : Checks localSum c.fastCost c.fastCost

attribute [oom_hint] Fast.a_le Fast.b_le

variable {c : Scale}

/-- The value of a fast computation: the sum over its instances of the power of two times the
product of the local sums. -/
def Fast.eval (f : c.Fast) (x : c.Tick → c.Input) : ℚ :=
  ∑ u, (f.inst u).elim 0 (fun p =>
    2 ^ p.exponent.val * ∏ i, f.localSum (p.code i, x ∘ p.read i))

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
