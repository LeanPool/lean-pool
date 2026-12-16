/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.ProjectiveRadical
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.FieldTerms
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Arithmetic conventions for C

We take number fields inside our fixed algebraic closure `K`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-- For number fields, use with `[NumberField E]`. -/
abbrev Num := IntermediateField ℚ K

/-- Absolute logarithmic projective height. -/
abbrev hgt {ι : Type} (x : ι → K) : ℝ := OAI.NumberTheory.Transcendence.Arith.projectiveHeight x

open Classical in
/-- Logarithmic radical in E. Intended for tuples defined over E. -/
def rad (E : Num) [NumberField E] {ι : Type} (x : ι → K) : ℝ :=
  if h : ∀ i, x i ∈ E then radical (fun i => (⟨x i, h i⟩ : E)) else 0

lemma rad_eq {E : Num} [NumberField E] {ι : Type} {x : ι → K} (h : ∀ i, x i ∈ E) :
    rad E x = radical (fun i => (⟨x i, h i⟩ : E)) := dite_eq_left h

/-- The three-coordinate arithmetic height bound with radical coefficient greater than one. -/
def Triple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u → ∃ C : ℝ,
    ∀ (E : Num) [NumberField E] (x : Fin 3 → K),
      (∀ i, x i ∈ E) → (∀ i, x i ≠ 0) → ∑ i, x i = 0 →
        hgt x ≤ c * rad E x + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded.Four
