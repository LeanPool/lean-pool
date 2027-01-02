/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word.Consequences

/-! # Tagged test families and their footprints -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tests

open Sheet Eul

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Tag]

/-- On every batch `S`, the test `Y S` has colors in the set of first axes of the edges of `S`. -/
def Tagged (Y : Tests T C) : Prop :=
  ∀ ⦃S⦄, Batch S → (Y S).Colors (⋃ e ∈ S, {(e.a : ℝ)})

variable {Y : Tests T C}

theorem Tagged.singleton (h : Y.Tagged) (e : Edge) :
    (Y {e}).Colors {(e.a : ℝ)} := by
  simpa using h (Batch.singleton e)

theorem Tagged.footprint (h : Y.Tagged) {S} (hs : Batch S) :
    (Y S).Colors ((fun n : ℕ => (n : ℝ)) '' (footprint S : Set ℕ)) := by
  intro u hu
  refine (h hs hu).mono (Set.iUnion_subset fun e => Set.iUnion_subset fun he => ?_)
  exact Set.singleton_subset_iff.mpr ⟨e.a, supp_subset he e.a_mem, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Tests
