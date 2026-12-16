/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.Definitions
import all LeanPool.BealConjecture.ProbeCalculus.Definitions

/-!
# Shifting worlds with assignments
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : ι → Type} {A : ∀ i, Env (X i)} {x : W.Val X} {s : ι → Plane} {a : Plane}

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x :=
  Internal.World.assigns_shiftSeq_iff hx

theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx

end OAI.NumberTheory.Beal.ProbeCalculus.World
