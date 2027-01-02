/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.ProdDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Extra
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.WordFamily

/-! # Consequences of `WordService` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor]

variable [C.Tag]

variable [C.Linear KB]
variable {ι : Type} (P : Finset ι → Pen T C) (color : ι → Set ℝ)

variable [DecidableEq ι]

variable [T.Laws] [C.Reg] [C.Compatible KB]

theorem word_spec : WordOutput P color (word P color) :=
  Classical.epsilon_spec (WordService.build ..)

theorem word_empty : word P color ∅ = P ∅ := (word_spec ..).empty

theorem word_singleton (i) : word P color {i} = P {i} := (word_spec ..).singleton i

variable {P color} {S : Finset ι} {V : C.Ob → Prop}

theorem WordInput.word_strict (h : WordInput P color S V) :
    StrictOn (word P color) color S :=
  (word_spec ..).strict h

theorem WordInput.word_fixed (h : WordInput P color S V) :
    StrictOn P color S → word P color S = P S :=
  (word_spec ..).fixed h

theorem WordInput.word_valued (h : WordInput P color S V) :
    (word P color S).All V := (word_spec ..).valued h

theorem WordInput.word_nonempty (h : WordInput P color S V) :
    (word P color S).dom.Nonempty := (word_spec ..).nonempty h

end OAI.NumberTheory.BSD.RADCOM.Pen
