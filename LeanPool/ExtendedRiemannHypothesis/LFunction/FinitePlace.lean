/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.RelativeLemmas

/-! # Transport finite places along isomorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Identify finite places along an isomorphism (contravariantly). -/
def finPlaceEquiv (e : K ≃+* L) : FinPlace L ≃ FinPlace K where
  toFun := FinPlace.comap e.toRingHom
  invFun := FinPlace.comap e.symm.toRingHom
  left_inv v := Place.fin.inj (Place.comap_symm_eq e (w := .fin v) rfl)
  right_inv v := Place.fin.inj (Place.comap_symm_eq e.symm (w := .fin v) rfl)

theorem finPlaceEquiv_apply (e : K ≃+* L) (v : FinPlace L) :
    finPlaceEquiv e v = v.comap e.toRingHom := rfl

@[simp]
theorem finPlaceEquiv_symm (e : K ≃+* L) :
    (finPlaceEquiv e).symm = finPlaceEquiv e.symm := rfl

@[simp]
theorem absNorm_finPlaceEquiv (e : K ≃+* L) (v : FinPlace L) :
    (finPlaceEquiv e v).asIdeal.absNorm = v.asIdeal.absNorm := by
  conv_rhs => rw [FinPlace.absNorm_relF (show v.comap e.toRingHom = finPlaceEquiv e v from rfl)]
  rw [FinPlace.relF_equiv, pow_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis
