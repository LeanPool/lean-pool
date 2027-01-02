/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Word.Equiv
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Grid

/-! # Definitions of word grids -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Word

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {α Λ : Type}

/-- All arrows `g.B f` and `g.σ a` of the grid are integral for the chart `d`. -/
structure Grid.Integral (g : Grid W α Λ) (d : Chart W.columnShell ℝ) : Prop where
  B (f) : d.Integral W.oneCol W.oneCol (g.B f).arr
  σ (a) : d.Integral W.oneCol W.oneCol (g.σ a).arr

variable [C.Tensor]

/-- A compatible system of grids: one on the letter object and one on each word object. -/
structure WordGrid (W : C.Ob) (α Λ : Type) where
  /-- The grid on the single letter object. -/
  letter : Grid W α Λ
  /-- The grid on the word object indexed by `I`. -/
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Grid (W.word I) (I × α) (I → Λ)

namespace WordGrid
variable (g : WordGrid W α Λ)

/-- Compatibility of word grids with the letter grid, renaming and splitting. -/
structure Valid : Prop where
  unary : (g.word Unit).Reindex g.letter (unaryCoord α) (unaryLabel Λ) W.id
  rename {I J : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (e : J ≃ I) :
    (g.word I).Reindex (g.word J) (renameCoord e α) (renameLabel e Λ) (W.wordRename e).inv
  split {I J K : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K] (e : J ⊕ K ≃ I) :
    (g.word I).IsProd (g.word J) (g.word K)
      (splitCoord e α) (splitLabel e Λ) (W.wordSplit e).inv

/-- The letter and word grids are integral for the charts of the words `d`. -/
structure Integral {U : Type} (d : Words W U) : Prop where
  letter (x : U) : g.letter.Integral (d.letter x)
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U) :
    (g.word I).Integral (d.chart x)

end WordGrid

/-- For every finite `α` and positive rank `r` there is a valid word grid with trivial lanes on an
object of rank `r`. -/
def GridRich (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] : Prop :=
  ∀ (α : Type) [Finite α] (r : ℝ), 0 < r →
    ∃ (W : C.Ob) (g : WordGrid W α Unit), W.rk = r ∧ g.Valid

end OAI.NumberTheory.BSD.RADCOM.C11
