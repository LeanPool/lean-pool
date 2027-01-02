/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Color
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Defs

/-! # The elliptic curve attached to each color -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Curve of a given color. -/
def Color.curve (c : Color) (E : Curve) : Curve :=
  match c with
  | .E => E
  | .M => Curve.aux

@[simp] lemma Color.curve_E (E : Curve) : Color.E.curve E = E := rfl
@[simp] lemma Color.curve_M (E : Curve) : Color.M.curve E = Curve.aux := rfl

lemma Curve.smooth_aux (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    Curve.aux.Smooth R where
  two := h.two
  three := h.three
  discr := by
    rw [show 4 * aux.a ^ 3 + 27 * aux.b ^ 2 = -(2^2) by decide]
    rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    exact (h.two.pow _).neg

instance Color.smooth_curve (c : Color) (E : Curve) {R : Type*} [CommRing R] [h : E.Smooth R] :
    (c.curve E).Smooth R := by
  cases c
  · exact h
  · exact E.smooth_aux

end OAI.NumberTheory.BSD.RADCOM
