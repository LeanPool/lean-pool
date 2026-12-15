/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Comparing self-adjoint Hermite operators by their parity blocks. -/

@[expose] public section

namespace C112

open InnerProductSpace ContinuousLinearMap
open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Equality in the three independent parity blocks determines a bounded
self-adjoint operator in a complete Hermite basis. -/
theorem eq_of_hermite_parity_entries (b : HilbertBasis ℕ ℂ H)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hee : ∀ j k, ⟪b (2 * j), A (b (2 * k))⟫ = ⟪b (2 * j), B (b (2 * k))⟫)
    (hoo : ∀ j k, ⟪b (2 * j + 1), A (b (2 * k + 1))⟫ = ⟪b (2 * j + 1), B (b (2 * k + 1))⟫)
    (heo : ∀ j k, ⟪b (2 * j), A (b (2 * k + 1))⟫ = ⟪b (2 * j), B (b (2 * k + 1))⟫) :
    A = B := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨n, rfl⟩
  apply b.repr.injective
  apply Subtype.ext
  funext m
  rw [b.repr_apply_apply, b.repr_apply_apply]
  have hm : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
  have hn : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · conv_lhs => rw [hm, hn]
    conv_rhs => rw [hm, hn]
    exact hee _ _
  · conv_lhs => rw [hm, hn]
    conv_rhs => rw [hm, hn]
    exact heo _ _
  · conv_lhs => rw [hm, hn]
    conv_rhs => rw [hm, hn]
    have h (j k : ℕ) :
        ⟪b (2 * j + 1), A (b (2 * k))⟫ = ⟪b (2 * j + 1), B (b (2 * k))⟫ := by
      calc
        _ = ⟪A (b (2 * j + 1)), b (2 * k)⟫ := by
          rw [← adjoint_inner_left, hA.adjoint_eq]
        _ = ⟪B (b (2 * j + 1)), b (2 * k)⟫ := by
          rw [← inner_conj_symm (𝕜 := ℂ) (A (b (2 * j + 1))) (b (2 * k)),
            ← inner_conj_symm (𝕜 := ℂ) (B (b (2 * j + 1))) (b (2 * k)), heo k j]
        _ = _ := by rw [← adjoint_inner_left, hB.adjoint_eq]
    exact h _ _
  · conv_lhs => rw [hm, hn]
    conv_rhs => rw [hm, hn]
    exact hoo _ _

end C112

end
