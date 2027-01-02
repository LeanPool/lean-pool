/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Compact
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Compact.Consequences

/-! Output of a guess-and-check with tag sockets. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

/-- An optional call. -/
@[oom_inline] abbrev Query (n w : ℕ) := Option (Call n w)

variable {n w : ℕ}

/-- The call in an optional query, defaulting to the idle call. -/
@[wire_rule] def called (q : Query n w) : Call n w :=
  q.getD (Call.idle ..)

/-- Tag validity on a possible call, crediting disabled calls. -/
def valid (q : Query n w) : ℚ := (called q).eval

@[simp] lemma valid_none : valid (n := n) (w := w) none = 1 :=
  Call.eval_idle

@[simp] lemma valid_some (c : Call n w) : valid (some c) = c.eval := rfl

/-- A sign together with a family of optional queries. -/
@[oom_inline] abbrev Finish (n w : ℕ) (I : Type) := SignType × (I → Query n w)

/-- The sign times the product of the validity values of all queries. -/
def weight {I : Type} [Fintype I] (x : Finish n w I) : ℚ :=
  x.1 * ∏ i, valid (x.2 i)

/-- The number of queries present in the finishing data. -/
def visits {I : Type} (x : Finish n w I) :=
  pop (fun i => (x.2 i).isSome)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
