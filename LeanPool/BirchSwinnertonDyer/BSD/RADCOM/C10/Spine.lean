/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Match.StageA
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.RigGuard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # The main realization interface -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Filter C11

/-- The hypothesis that a good room over suitable categories yields the required ultrafilter
realization. -/
public class Spine : Prop where
  realize
      {W V : Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
      (hp : HasPerm W.N)
      {Uj : Ultrafilter ℕ} [FreeUl Uj]
      {J : Joint Uj W V} [Shifted J]
      (δ : J.Const) [δ.toMap.Here] [δ.toMap.Linear KB]
      {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
      [r.Good] [r.Φ.Optimal] :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D : Coh) (_ : D.Here) (_ : D.Linear KB),
    ∃ L : Joint U V D, Shifted L ∧ L.Linear KB ∧
    ∃ (M : Rig δ.toStrong L r.Φ) (β : Beta) (A : ℕ → StageA D.G),
      (β : ℝ) = (a : ℝ)⁻¹ ∧ StageA.ValidSeq β atTop A ∧
      ∀ n, (M.worldGuard β).Holds (A n).raw

end OAI.NumberTheory.BSD.RADCOM.C10
