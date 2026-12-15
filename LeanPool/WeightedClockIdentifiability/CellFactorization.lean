/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.K4BranchCompleteness
public import LeanPool.WeightedClockIdentifiability.PhysicalResponse

/-! A selected cell remains part of the full physical network. Its six actual
incidence columns retain the K4 cycle relations after row replacement,
restriction and multiplication by the full inverse. No isolated-cell generator
or projected inverse is substituted for the global model. -/

@[expose] public section

namespace CXS6106n.CellFactorization
open Matrix K4BranchCompleteness
open CXS61.PhysicalResponse
noncomputable section
variable {E H R : Type*} [Fintype E] [DecidableEq E] [Fintype H]

/-- The tail vertex of each of the six oriented edges in a cell. -/
def cellTail : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
/-- The head vertex of each of the six oriented edges in a cell. -/
def cellHead : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

/-- The three incidence-column relations of the triangular faces in a cell. -/
def ColumnRelations (U : Matrix H E ℝ) (cell : Fin 6 → E) : Prop :=
  ∀ h q, U h (cell (chord q)) =
    U h (cell (star (right q))) - U h (cell (star (left q)))

omit [Fintype E] [DecidableEq E] in
theorem multiplication_preserves_columns (X : Matrix R H ℝ) (U : Matrix H E ℝ)
    (cell : Fin 6 → E) (hu : ColumnRelations U cell) :
    ColumnRelations (X * U) cell := by
  intro r q
  simp only [Matrix.mul_apply]
  simp_rw [hu _ q, mul_sub, Finset.sum_sub_distrib]

omit [Fintype E] [DecidableEq E] in
theorem cell_factor (X : Matrix E E ℝ) (cell : Fin 6 → E)
    (hx : ColumnRelations X cell) : ∃ C : Rows, X.submatrix cell cell = C * U4 := by
  let C : Rows := fun e i => X (cell e) (cell (star i))
  refine ⟨C, ?_⟩
  rw [← kernelMatrix_eq_mul]
  ext e f
  fin_cases f
  · rfl
  · rfl
  · rfl
  · exact hx (cell e) 0
  · exact hx (cell e) 1
  · exact hx (cell e) 2

variable {n : ℕ}
omit [Fintype E] [DecidableEq E] in
theorem incidence_columns (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (v : Fin 4 → Fin (n + 1))
    (hs : ∀ e, src (cell e) = v (cellTail e))
    (hd : ∀ e, dst (cell e) = v (cellHead e)) :
    ColumnRelations (edgeIncidence src dst) cell := by
  intro i q
  fin_cases q <;>
    simp [edgeIncidence, hs, hd, K4BranchCompleteness.star, chord, left, right, cellTail, cellHead]

omit [Fintype E] [DecidableEq E] in
theorem zero_root_columns (U : Matrix (Fin (n + 1)) E ℝ) (cell : Fin 6 → E)
    (hu : ColumnRelations U cell) : ColumnRelations (zeroRootRow U) cell := by
  intro i q
  by_cases hi : i = 0
  · subst i; simp [zeroRootRow]
  · simpa [zeroRootRow, hi] using hu i q

omit [Fintype E] [DecidableEq E] in
theorem hidden_columns (U : Matrix (Fin (n + 1)) E ℝ) (cell : Fin 6 → E)
    (hu : ColumnRelations U cell) : ColumnRelations (hiddenRows U) cell := by
  intro i q
  exact hu i.succ q

omit [DecidableEq E] in
/-- Both actual global physical transfer matrices restrict to the required
real K4 column factorization on any correctly oriented selected cell. -/
theorem physical_cell_factors (src dst : E → Fin (n + 1))
    (forward reverse : E → ℝ) (cell : Fin 6 → E) (v : Fin 4 → Fin (n + 1))
    (hs : ∀ e, src (cell e) = v (cellTail e))
    (hd : ∀ e, dst (cell e) = v (cellHead e)) :
    let U := edgeIncidence src dst (K := ℝ)
    let Vt := edgeRateTranspose src dst forward reverse
    let L := U * Vt
    (∃ C : Rows, (Vt * (normalized L)⁻¹ * zeroRootRow U).submatrix cell cell = C * U4) ∧
    (∃ C : Rows, (hiddenCols Vt * (killed L)⁻¹ * hiddenRows U).submatrix cell cell = C * U4) := by
  dsimp only
  have hu := incidence_columns src dst cell v hs hd
  constructor
  · apply cell_factor
    exact multiplication_preserves_columns _ _ cell (zero_root_columns _ cell hu)
  · apply cell_factor
    exact multiplication_preserves_columns _ _ cell (hidden_columns _ cell hu)

end
end CXS6106n.CellFactorization
