/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite eigenbasis weights from matrix trace

Cyclic trace reduces the weighted trace of a conjugated diagonal matrix to
finite eigenbasis weights.
-/

@[expose] public section

noncomputable section
open Matrix

namespace C149.ProfileIntegral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cyclic trace reduces any spectral-projector or CFC-log trace to its
literal finite eigenbasis weights; no positivity or commutativity of `C` is
needed. -/
theorem trace_mul_conj_diagonal (C U : Matrix n n ℂ) (d : n → ℂ) :
    trace (C * (U * diagonal d * Uᴴ)) =
      ∑ i, (Uᴴ * C * U) i i * d i := by
  calc
    trace (C * (U * diagonal d * Uᴴ)) =
        trace (Uᴴ * (C * (U * diagonal d))) :=
      Matrix.trace_mul_cycle' C (U * diagonal d) Uᴴ
    _ = trace ((Uᴴ * C * U) * diagonal d) := by
      simp only [Matrix.mul_assoc]
    _ = ∑ i, (Uᴴ * C * U) i i * d i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

end C149.ProfileIntegral
