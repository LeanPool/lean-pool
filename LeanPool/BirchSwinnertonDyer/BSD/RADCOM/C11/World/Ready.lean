/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Realize
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Bare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Pre-grade readiness

For each probe, V bundles (all translates) are ready on the blank
pack, at some shift.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict]
  {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D}
  {P : Type}

/-- For every probe, the V bundles are ready on the blank pack at some shift. -/
structure Ready (r : Realize G F L P) (M : Rig F L Φ) : Prop where
  ready (p : P) : ∃ c, M.Ready c r.blank (r.V p)

end OAI.NumberTheory.BSD.RADCOM.Realize
