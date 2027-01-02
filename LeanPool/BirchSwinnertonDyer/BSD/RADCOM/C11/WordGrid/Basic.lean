/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Reindex

/-!
Compatibility with append (word + letter) and pair (two letters).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Valid
open Sheet Word

variable {C : Sheet} [C.Linear KB] [C.Tensor] {W : C.Ob} {α Λ : Type}
variable {g : WordGrid W α Λ} (hg : g.Valid)
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

include hg

theorem pair (e : Unit ⊕ Unit ≃ I) :
    (g.word I).IsProd g.letter g.letter
      (pairCoord e α) (pairLabel e Λ) (W.wordSplit e).inv := by
  have h := (hg.split e).reindex hg.unary hg.unary
  rw [← Ob.id_mul, Arr.comp_id] at h
  · exact h
  · rw [Arr.src_inv, (W.wordSplit_on e).tgt, W.word_unary]

theorem append {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (e : J ⊕ Unit ≃ I) :
    (g.word I).IsProd (g.word J) g.letter
      (appendCoord e α) (appendLabel e Λ) (W.wordSplit e).inv := by
  have h := (hg.split e).reindex (.refl _) hg.unary
  rw [← Ob.id_mul, Arr.comp_id] at h
  · exact h
  · rw [Arr.src_inv, (W.wordSplit_on e).tgt, W.word_unary]

end OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Valid
