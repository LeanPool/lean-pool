/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Packet

/-!
Registry single axis shift (Activation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

variable {E : EC.Env}

namespace Rack
/-- Shortcut keeping the search for `DecidableEq r.Axis` small. -/
instance decidableEqCol (r : Rack) : DecidableEq r.Col := inferInstance

variable {r : Rack} (u : EC.Job E) (a : r.Row) (c : r.Col) (z : EC.Grid u.d)

theorem letter_single (p : r.Packet u) :
    (advance (Pi.single (a,c) z) p).2.2.1 a =
      p.2.2.1 a + signal p.1 p.2.1 c • r.chop u a.1 z := by
  have e (b : r.Col) :
      (Pi.single (a,c) z : r.Registry u) (a,b) = if b = c then z else 0 := by
    simp [Pi.single_apply]
  change _ + r.chop u a.1 (∑ b : r.Col,
    signal p.1 p.2.1 b • (Pi.single (a,c) z : r.Registry u) (a,b)) = _
  simp only [e,smul_ite,smul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),map_zsmul]

theorem letter_single_other (p : r.Packet u) (b : r.Row) (h : b ≠ a) :
    (advance (Pi.single (a,c) z) p).2.2.1 b = p.2.2.1 b := by
  change _ + r.chop u b.1 (∑ d : r.Col,
    signal p.1 p.2.1 d • (Pi.single (a,c) z : r.Registry u) (b,d)) = _
  simp [h]
end Rack

/-- The registry equal to `z` at entry `(r, c)` and zero elsewhere. -/
@[internal] def inset (r : Row) (c : Col) (z : GridM E) : Registry E :=
  ★(Pi.single (r,c) z)

end OAI.NumberTheory.RankCircuits.Igneous
