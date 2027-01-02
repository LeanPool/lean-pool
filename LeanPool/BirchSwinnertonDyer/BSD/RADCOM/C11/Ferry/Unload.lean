/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Ferry.Chest
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Palette.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Witness
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Unload a vertical chest into calibration data
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Diag
open scoped Quaternion

/-- Task class asserting that a valid vertical chest and palette can be unloaded into calibration
data. -/
class Unload : Prop where
  realize
      {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear KB]
      {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
      {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
      {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
      {M : Rig F L Φ}
      {S T : Shell D.G}
      {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
      {p : Palette G F L S T} (hp : p.Valid M c d b)
      {a : ℕ} {I : Type} [Fintype I] {k : Chest S T a I}
      (hk : k.Valid c d b) (hn : p.Neutral k.one.base) :
    ∃ m : C12.CalBase D a I (ZSeq G ι), m.Valid M

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
