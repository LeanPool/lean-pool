/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Zonal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Defs.Consequences

/-! # Absolute value picked by an evaluation

Each evaluation focuses on one absolute value. It sees the projector
to a zone as identity or zero (up to nulls) according as that value
is in the zone or not.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Ev

variable {W : Coh} [W.Zonal] {r : RP}

/-- The absolute value picked by this evaluation. -/
def focus (ω : (W.place r).Ev) : Abs r :=
  Classical.epsilon fun v => ∀ S : Zone r,
    v ∈ S ↔ 0 < ω.len (W.project S ((W.place r).tape 1)).im

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Ev
