/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Block

/-! # Repeated diagonal matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- Repeat each coordinate of a column n times, normalized. -/
def repMat (D : Type) [Finite D] (n : ℕ) : QMat (D × Fin n) D :=
  (Real.sqrt n)⁻¹ • QMat.select Prod.fst

/-- The matrix `a⁻¹ • 1` plus the push of `C - 1` onto `n` repeated copies. -/
def repDiag (a : ℕ) {D : Type} [Finite D] (n : ℕ) (C : HMat D) :
    HMat (D × Fin n) :=
  (a : ℝ)⁻¹ • 1 + (C - 1).push (repMat D n)

end OAI.NumberTheory.BSD.RADCOM.C10
