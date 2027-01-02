/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Spectates
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Installation service for word grids -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
open Sheet

/-- Theorem interface for installing a valid word grid through a link into words over a stack. -/
class InstallService : Prop where
  install {N C : Sheet}
      [N.Tensor] [N.Linear KB]
      [C.Tensor] [C.Linear KB] [C.Compatible KB]
      [C.Rectangle] [C.Length] [C.Ab] [C.Biexact] [C.Complete] [C.ProductLength]
      {Φ : N.Map C} [Φ.Sym] [Φ.Linear KB]
      {Λ α U : Type} [Finite Λ]
      (l : Φ.Link) (g₀ : WordGrid l.src α Unit) (valid : g₀.Valid)
      (s : C.Stack Λ)
      (d : Words (s.total * l.tgt) U) (law : d.Law)
      (spec : d.Spectates s.total l)
      (lane : ∀ (i : Λ) (x : U), (d.letter x).Integral
        (s.total * l.tgt).oneCol (s.total * l.tgt).oneCol
        ((s.inc i ⊚ s.pr i) * l.tgt.id)) :
    ∃ g : WordGrid (s.total * l.tgt) α Λ, g.Valid ∧ g.Integral d ∧
      (∀ i, (g.letter.lane {i}).arr = (s.inc i ⊚ s.pr i) * l.tgt.id) ∧
      (∀ f, ∃ a : l.tgt.End, (g.letter.zone f).arr = s.total.id * a.arr) ∧
      (∀ v, ∃ a : l.tgt.End, (g.letter.σ v).arr = s.total.id * a.arr)

end OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
