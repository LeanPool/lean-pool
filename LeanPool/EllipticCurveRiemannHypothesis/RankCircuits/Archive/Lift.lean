/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Clones
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Lane

/-! # Cloning lifts over the actor and active index sets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

namespace Igneous

variable (E : EC.Env)

/-- Matrices over `field E` with rows and columns indexed by `Actor E`. -/
abbrev ActorMat := (field E).mat (Actor E) (Actor E)
/-- Matrices over `field E` with rows and columns indexed by `Active E`. -/
abbrev ActiveMat := (field E).mat (Active E) (Active E)

/-- Lift actor matrix to active lanes. -/
abbrev awaken : ActorMat E → ActiveMat E := (field E).strand _

theorem awaken_clone : NF.Clones (awaken E) :=
  (field E).clones_strand ..

end Igneous

namespace Archive

variable (z : Archive)

/-- Lift an active matrix to the main station. -/
@[internal] def mainLift (A : ActiveMat z.E) : z.main.mat :=
  z.k.ditto z.Spect (z.k.strand (Pack z.E) A)

theorem mainLift_clone : NF.Clones z.mainLift :=
  (z.k.clones_ditto ..).comp (z.k.clones_strand ..)

example (A B : ActorMat z.E) :
    z.mainLift (awaken z.E (A+B)) =
      z.mainLift (awaken z.E A) + z.mainLift (awaken z.E B) := by
  rw [(awaken_clone z.E).add, z.mainLift_clone.add]

end Archive
end OAI.NumberTheory.RankCircuits
