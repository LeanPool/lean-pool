/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.PiKron

-- Modified by Lean Pool contributors for this port.

/-!
# Logical gates

Eastin and Knill call a unitary `U` logical when it maps the code into itself, `P U P = U P`.
`IsLogical` asks instead that `U` commute with `P`. For unitaries in finite dimensions the two
agree: if `U` maps the code into itself, then `U P Uᴴ` is a projector inside `P` with the same
trace, so it equals `P`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- A transversal gate commutes with the code projector exactly when it maps the code into
itself, `P U P = U P`, Eastin and Knill's definition of a logical gate. -/
theorem isLogical_iff {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsCodeProjector P)
    (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    IsLogical P g ↔ P * transversal g * P = transversal g * P := by
  have hmem := transversal_mem_unitaryGroup g
  set U := transversal g
  have hU' : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at hmem
    exact hmem
  change U * P = P * U ↔ _
  constructor
  · intro h
    calc P * U * P = P * (U * P) := mul_assoc _ _ _
      _ = P * (P * U) := by rw [h]
      _ = P * U := by rw [← mul_assoc, hP.isIdempotentElem.eq]
      _ = U * P := h.symm
  · intro h
    set Q := U * P * Uᴴ with hQdef
    have hPQ : P * Q = Q := by
      rw [hQdef, ← mul_assoc, ← mul_assoc, h]
    have hQ : IsStarProjection Q := by
      refine { isIdempotentElem := ?_, isSelfAdjoint := ?_ }
      · change Q * Q = Q
        rw [hQdef]
        calc U * P * Uᴴ * (U * P * Uᴴ) = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [mul_assoc]
          _ = U * P * Uᴴ := by rw [hU', mul_one, mul_assoc U P P, hP.isIdempotentElem.eq]
      · change Qᴴ = Q
        rw [hQdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          show Pᴴ = P from hP.isSelfAdjoint, mul_assoc]
    have hD := hQ.sub_of_mul_eq_right hP hPQ
    have htr : (P - Q).trace = 0 := by
      rw [trace_sub, hQdef, mul_assoc, trace_mul_comm, mul_assoc, hU', mul_one, sub_self]
    have hzero : P - Q = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by
      rw [show (P - Q)ᴴ = P - Q from hD.isSelfAdjoint, hD.isIdempotentElem.eq, htr])
    have hQP : Q = P := (sub_eq_zero.mp hzero).symm
    calc U * P = U * P * (Uᴴ * U) := by rw [hU', mul_one]
      _ = Q * U := by rw [hQdef]; simp only [mul_assoc]
      _ = P * U := by rw [hQP]

end EastinKnill
