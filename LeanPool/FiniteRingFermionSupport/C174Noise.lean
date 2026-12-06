/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The canonical noise rate

The centered jumps and the normalized Hilbert–Schmidt square are the
ones in equation (3).
-/

open Matrix
open scoped BigOperators ComplexOrder

@[expose] public section

noncomputable section

namespace C174Noise

variable {n ι : Type*} [Fintype n]

/-- The normalized matrix trace. -/
def normalizedTrace (V : Matrix n n ℂ) : ℂ := V.trace / (Fintype.card n : ℂ)

/-- Remove the scalar part of a jump. -/
def centered [DecidableEq n] (V : Matrix n n ℂ) : Matrix n n ℂ :=
  V - normalizedTrace V • (1 : Matrix n n ℂ)

/-- The squared normalized Hilbert–Schmidt norm of a matrix. -/
def hsSq (V : Matrix n n ℂ) : ℝ := (Vᴴ * V).trace.re / (Fintype.card n : ℝ)

/-- The canonical nonnegative noise rate for a finite jump family. -/
def noiseRate [DecidableEq n] [Fintype ι] (V : ι → Matrix n n ℂ) : ℝ := ∑ i, hsSq (centered (V i))

theorem centered_eq_zero_iff [DecidableEq n] [Nonempty n] (V : Matrix n n ℂ) :
    centered V = 0 ↔ ∃ z : ℂ, V = z • (1 : Matrix n n ℂ) := by
  constructor
  · intro h
    exact ⟨normalizedTrace V, sub_eq_zero.mp h⟩
  · rintro ⟨z, rfl⟩
    have hcard : (Fintype.card n : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card n ≠ 0)
    have ht : normalizedTrace (z • (1 : Matrix n n ℂ)) = z := by
      simp [normalizedTrace, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hcard]
    simp [centered, ht]

theorem hsSq_nonneg (V : Matrix n n ℂ) : 0 ≤ hsSq V := by
  have hv := (Matrix.posSemidef_conjTranspose_mul_self V).trace_nonneg
  exact div_nonneg (RCLike.nonneg_iff.mp hv).1 (Nat.cast_nonneg _)

theorem hsSq_pos [Nonempty n] (V : Matrix n n ℂ) (h : V ≠ 0) : 0 < hsSq V := by
  have hpos : (0 : ℂ) < (Vᴴ * V).trace :=
    lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self V).trace_nonneg
      (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h))
  exact div_pos (RCLike.pos_iff.mp hpos).1 (Nat.cast_pos.mpr Fintype.card_pos)

theorem noiseRate_pos_iff [DecidableEq n] [Nonempty n] [Fintype ι] (V : ι → Matrix n n ℂ) :
    0 < noiseRate V ↔ ∃ i, ¬ ∃ z : ℂ, V i = z • (1 : Matrix n n ℂ) := by
  constructor
  · intro hPos
    by_contra! h
    have hc (i : ι) : centered (V i) = 0 := (centered_eq_zero_iff _).mpr (h i)
    simp [noiseRate, hc, hsSq] at hPos
  · rintro ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => hsSq_nonneg _) ⟨i, Finset.mem_univ i,
      hsSq_pos _ (mt (centered_eq_zero_iff _).mp hi)⟩

end C174Noise

end

end
