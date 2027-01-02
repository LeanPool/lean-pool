/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Collision law interface -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

/-- Theorem interface: a ready phase family satisfies the energy collision law. -/
class CollisionThm : Prop where
  collision {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
      {R : Rotation (W.evalBase S) G} (h : F.Ready R) :
    C09.Energy.CollisionLaw R F.h (fun B => F.charge B 0)

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
