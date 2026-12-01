/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RotationPowers

/-! # Literal transfer between equal-length periods with a long common factor -/

@[expose] public section

namespace ART

/-- A common whole period identifies cyclic cuts of two equal-length
periods. Every factor of a power of one then occurs in a power of the other.
The periods themselves need not have the same initial phase. -/
theorem exists_power_infix_transfer_of_equal_period_lengths {α : Type*}
    (a b w u : List α) (K J L : ℕ)
    (hwA : w <:+: (List.replicate K a).flatten)
    (hwB : w <:+: (List.replicate J b).flatten)
    (hlen : b.length = a.length) (hlong : a.length ≤ w.length)
    (hu : u <:+: (List.replicate L b).flatten) :
    ∃ M : ℕ, u <:+: (List.replicate M a).flatten := by
  obtain ⟨P, Q, ha, hpreA⟩ := exists_cyclic_cut_prefix_of_long_factor a w K hwA hlong
  obtain ⟨R, S, hb, hpreB⟩ := exists_cyclic_cut_prefix_of_long_factor b w J hwB
    (by simpa only [hlen] using hlong)
  have hcutslen : (Q ++ P).length = (S ++ R).length := by
    have hA := congrArg List.length ha
    have hB := congrArg List.length hb
    simp only [List.length_append] at hA hB ⊢
    omega
  have hcuts : Q ++ P = S ++ R :=
    (List.prefix_of_prefix_length_le hpreA hpreB hcutslen.le).eq_of_length hcutslen
  have hrotA : List.IsRotated a (Q ++ P) := by rw [ha]; exact List.isRotated_append
  have hrotB : List.IsRotated (S ++ R) b := by rw [hb]; exact List.isRotated_append
  rw [hcuts] at hrotA
  obtain ⟨i, hi⟩ := hrotA.trans hrotB
  have hrotate := rotate_flatten_replicate a L i
  rw [hi] at hrotate
  have hdouble := rotate_isInfix_double (List.replicate L a).flatten i
  rw [hrotate] at hdouble
  refine ⟨L + L, hu.trans ?_⟩
  simpa only [List.replicate_add, List.flatten_append] using hdouble

end ART
