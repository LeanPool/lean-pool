/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.RigGuard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Guard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Validity of the arithmetic guard

* Grouping closure, via regrouping bundles/packs and hence words and columns.
* Horizontal variance, via realized horizontal bundle degrees.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag
universe u

/-- Theorem interface stating that the world guard of a rig is valid. -/
class GuardService : Prop where
  worldGuard_valid
    {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.G.Linear KB]
    {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    (M : Rig F L Φ) (β : Beta) :
    (M.worldGuard β).Valid β

end OAI.NumberTheory.BSD.RADCOM.C11
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Rig
export OAI.NumberTheory.BSD.RADCOM.C11.GuardService (worldGuard_valid)
end OAI.NumberTheory.BSD.RADCOM.Diag.Rig
