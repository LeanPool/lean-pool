/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.PadicLogarithms.Log.Def
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Padic

/-! Gross–Kuz'min specification. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open NumberField Arith

/-- The vector of local norm logarithms at all places over p. -/
def normLog {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : F) (v : PPlace F p) : ℚ_[p] :=
  Padic.log (Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u))

/-- `thm:reg`(ii), Gross–Kuz'min in its p-unit formulation.

The vectors of norm logarithms for p-units span the sum-zero hyperplane. -/
def GrossKuzmin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PPlace F p → ℚ_[p]),
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => normLog p (u.val : F))) ↔
    ∑ v, x v = 0

end OAI.NumberTheory.Transcendence.PadicLogarithms
