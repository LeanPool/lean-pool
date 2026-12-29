/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.QGroup

/-!
# Elementary matrices over the integers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

namespace GL2

variable {R : Type*} [CommRing R] (x : GL2 R) (h : det x = 1)

/-- A determinant-one element of `GL2 R` as an element of the special linear group. -/
def toSL (h : det x = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨mat x, by simp [h]⟩

@[simp] lemma ofSL_toSL : ofSL (toSL x h) = x := rfl

end GL2

namespace SG

variable (R : Type*) [CommRing R]

/-- The integer upper unipotent matrix with entry `n`, in `SG`. -/
def upper (n : ℤ) : SG :=
  GL2.toSL (GL2.upper n) (by simp)

@[simp] lemma ofSL_upper (n : ℤ) :
    GL2.ofSL (upper n) = GL2.upper n := rfl

@[simp] lemma sg_upper (n : ℤ) :
    sg R (upper n) = GL2.upper (n : R) := by simp [sg]

@[simp] lemma sgQ_upper (n : ℤ) :
    sgQ (upper n) = QG.upper n := QG.ext (sg_upper ℚ n)

/-- The integer lower unipotent matrix with entry `n`, in `SG`. -/
def lower (n : ℤ) : SG :=
  GL2.toSL (GL2.lower n) (by simp)

@[simp] lemma ofSL_lower (n : ℤ) :
    GL2.ofSL (lower n) = GL2.lower n := rfl

@[simp] lemma sg_lower (n : ℤ) :
    sg R (lower n) = GL2.lower (n : R) := by simp [sg]

@[simp] lemma sgQ_lower (n : ℤ) :
    sgQ (lower n) = QG.lower n := QG.ext (sg_lower ℚ n)

/-- The matrix `GL2.turn` regarded as an element of `SG`. -/
def turn : SG :=
  GL2.toSL GL2.turn (by simp)

@[simp] lemma ofSL_turn :
    GL2.ofSL turn = GL2.turn := rfl

@[simp] lemma sg_turn :
    sg R turn = GL2.turn := by simp [sg]

@[simp] lemma sgQ_turn :
    sgQ turn = QG.turn := QG.ext (sg_turn ℚ)

end SG

end OAI.NumberTheory.RankCircuits.XL.Auto
