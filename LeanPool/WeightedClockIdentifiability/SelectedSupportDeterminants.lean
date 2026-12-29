/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ForestObservations29
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Embed the prescribed five-edge settings into an arbitrary exterior edge
type. All unselected edge increments are exactly zero. -/

@[expose] public section

namespace CXS6106n.SelectedSupportDeterminants
open Matrix ForestObservations29
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The increment on the full graph induced by the selected support. -/
def liftIncrement (cell : Fin 5 → E) (F : Finset (Fin 5)) (d : ℝ) : E → ℝ :=
  fun e => if e ∈ F.image cell then d else 0

omit [Fintype E] in
lemma liftIncrement_pos (cell : Fin 5 → E) (F : Finset (Fin 5))
    (d : ℝ) (hd : 0 ≤ d) : ∀ e, 0 < 1 + liftIncrement cell F d e := by
  intro e
  simp only [liftIncrement]
  split_ifs <;> linarith

/-- Sylvester's determinant identity gives the local selected matrix for ANY
support, before specializing to the exact fourteen supports. -/
theorem selected_det (X : Matrix E E ℝ) (cell : Fin 5 → E)
    (hc : Function.Injective cell) (F : Finset (Fin 5)) (d : ℝ) :
    (1 + diagonal (liftIncrement cell F d) * X).det =
      actualDet (X.submatrix cell cell) F d := by
  let U : Matrix E (Fin 5) ℝ := fun e i => if e = cell i then 1 else 0
  let V : Matrix (Fin 5) E ℝ := fun i e => increment F d i * X (cell i) e
  have huv : diagonal (liftIncrement cell F d) * X = U * V := by
    ext i j
    change (∑ k, diagonal (liftIncrement cell F d) i k * X k j) =
      ∑ t : Fin 5, U i t * V t j
    by_cases hi : ∃ t, cell t = i
    · obtain ⟨t, rfl⟩ := hi
      have him : cell t ∈ F.image cell ↔ t ∈ F := by
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨s,hs,he⟩
          exact hc he ▸ hs
        · intro ht
          exact ⟨t,ht,rfl⟩
      simp [Matrix.diagonal, U,V,increment,liftIncrement, hc.eq_iff, ite_mul]
    · have him : i ∉ F.image cell := by
        intro he
        obtain ⟨t,_,ht⟩ := Finset.mem_image.mp he
        exact hi ⟨t,ht⟩
      have ht : ∀ t, i ≠ cell t := by
        intro t he
        exact hi ⟨t,he.symm⟩
      simp only [diagonal, liftIncrement, Finset.mem_image, of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ht, Finset.sum_const_zero,
        ite_eq_right_iff, mul_eq_zero, forall_exists_index, and_imp, U, V]
      intro t _ he
      exact False.elim (hi ⟨t,he⟩)
  have hvu : V * U = diagonal (increment F d) * X.submatrix cell cell := by
    ext i j
    change (∑ e : E, V i e * U e j) =
      ∑ k : Fin 5, diagonal (increment F d) i k * X (cell k) (cell j)
    simp [Matrix.diagonal,V,U,mul_ite,ite_mul]
  rw [huv,Matrix.det_one_add_mul_comm,hvu]
  rfl

end
end CXS6106n.SelectedSupportDeterminants
