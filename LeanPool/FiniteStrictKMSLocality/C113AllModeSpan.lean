/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde

/-! The modal spanning step in C113 Appendix B.3. -/

@[expose] public section

namespace C113

open Module

/-- The first `d` iterates of a vector with every mode present span the modal
coordinate space when the frequencies are distinct, as in (B.8). -/
theorem all_modes_span {F : Type*} [Field F] {d : ℕ} (freq a : Fin d → F)
    (hlam : Function.Injective freq) (ha : ∀ j, a j ≠ 0) :
    Submodule.span F (Set.range fun m : Fin d ↦ fun j ↦ freq j ^ m.val * a j) = ⊤ := by
  classical
  let A := Matrix.diagonal a * Matrix.vandermonde freq
  have hdet : A.det ≠ 0 := by
    rw [show A.det = (∏ i, a i) * (Matrix.vandermonde freq).det by
      rw [Matrix.det_mul, Matrix.det_diagonal]]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)
  have hcol : LinearIndependent F (fun m : Fin d ↦ fun j ↦ freq j ^ m.val * a j) := by
    have hentries : (fun m : Fin d ↦ fun j ↦ A j m) =
        (fun m : Fin d ↦ fun j ↦ freq j ^ m.val * a j) := by
      funext m j
      simp only [A, Matrix.diagonal_mul, Matrix.vandermonde_apply, mul_comm]
    exact hentries ▸ Matrix.linearIndependent_cols_of_det_ne_zero hdet
  apply hcol.span_eq_top_of_card_eq_finrank'
  simp

end C113

end
