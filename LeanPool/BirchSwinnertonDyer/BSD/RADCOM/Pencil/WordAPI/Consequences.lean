/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.ProdMap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Constant
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.WordAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.WordFamily
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word.Consequences

/-! # Consequences of `WordService` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor] {F G H : Pen T C} {V : C.Ob → Prop}

variable [C.Linear KB]

variable [C.Tag] {ι : Type} {P Q : Finset ι → Pen T C} {color : ι → Set ℝ}
variable {S a b : Finset ι} {i : ι}

variable [DecidableEq ι]

namespace WordInput

variable [T.Laws] [C.Reg] [C.Compatible KB]

theorem word_input (h : WordInput P color S V) : WordInput (word P color) color S V :=
  h.congr (word_empty ..) (fun _ _ => word_singleton ..)

theorem word_idem (h : WordInput P color S V) :
    word (word P color) color S = word P color S :=
  h.word_input.word_fixed h.word_strict

theorem word_supp (h : WordInput P color S V) :
    (word P color S).supp = S.biUnion fun i => (P {i}).supp := by
  simpa only [word_singleton] using h.word_strict.supp Finset.Subset.rfl

theorem word_sound (h : WordInput P color S V) :
    (word P color S).Sound V :=
  ⟨⟨h.word_strict.ex Finset.Subset.rfl,h.word_strict.linear Finset.Subset.rfl,
      h.word_nonempty⟩, h.word_valued⟩

end WordInput

end OAI.NumberTheory.BSD.RADCOM.Pen
