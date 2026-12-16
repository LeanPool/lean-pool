/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Arithmetic
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.RadicalProperties
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-! # Field of evaluation -/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {ι : Type}

lemma hgt_eq {E : Num} [NumberField E] [Finite ι] {x : ι → K} (h : ∀ i, x i ∈ E) :
    hgt x = tupleHeight (fun i => (⟨x i, h i⟩ : E)) := by
  rw [tupleHeight_eq]
  exact OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map E.val (fun i => ⟨x i, h i⟩)

lemma rad_nonneg (E : Num) [NumberField E] (x : ι → K) : 0 ≤ rad E x := by
  unfold rad
  split
  · exact radical_nonneg _
  · exact le_refl _

end OAI.NumberTheory.Vojta.Unbounded.Four
