/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness
public import LeanPool.WeightedClockIdentifiability.LocalRowCancellation

/-! DRE10 actual selected numerator blocks in an arbitrary finite exterior.
Only the three selected sensor spokes enter these rate rows. No global
RootStar, isolated cell generator, or equality of exterior matrices is used. -/

@[expose] public section

namespace CXS6106n.PartialLocalFactors
open Matrix K4BranchCompleteness CellFactorization CellObservationUniqueness
open CXS61.PhysicalResponse LocalRowCancellation
open scoped BigOperators
noncomputable section

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The map placing local vertices in the physical graph. -/
def vertexMap (w : Fin 3 → Fin n) : Fin 4 → Fin (n+1) :=
  ![0,(w 0).succ,(w 1).succ,(w 2).succ]

/-- The rows belonging to the selected local factor. -/
def localRows (f r : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![r 0,0,0; 0,r 1,0; 0,0,r 2;
     -f 3,r 3,0; -f 4,0,r 4; 0,-f 5,r 5]

/-- The matrix that embeds cell coordinates into the physical state space. -/
def injection (w : Fin 3 → Fin n) : Matrix (Fin n) (Fin 3) ℝ :=
  fun i j => if i = w j then 1 else 0

lemma injection_right (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin 3 → Fin n) :
    M * injection w = M.submatrix id w := by
  ext i j
  simp [Matrix.mul_apply, injection]

lemma injection_left (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin 3 → Fin n) :
    (injection w).transpose * M = M.submatrix w id := by
  ext i j
  simp [Matrix.mul_apply, injection]

lemma injection_green (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin 3 → Fin n) :
    (injection w).transpose * M * injection w = M.submatrix w w := by
  rw [injection_left]
  ext i j
  simp [Matrix.mul_apply, injection]

omit [Fintype E] [DecidableEq E] in
lemma selected_hidden_incidence (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (cellTail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (cellHead e)) :
    (hiddenRows (edgeIncidence src dst (K:=ℝ))).submatrix id cell =
      injection w * U4 := by
  ext i e
  fin_cases e <;>
    simp [hiddenRows, edgeIncidence, Matrix.submatrix, hs, hd, cellTail,
      cellHead, vertexMap, injection, U4, Matrix.mul_apply,
        Fin.sum_univ_three] <;> split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] in
lemma selected_hidden_rate (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (cellTail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (cellHead e)) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix cell id =
      localRows (f ∘ cell) (r ∘ cell) * (injection w).transpose := by
  ext e i
  fin_cases e <;>
    simp [hiddenCols, edgeRateTranspose, Matrix.submatrix, hs, hd, cellTail,
      cellHead, vertexMap, injection, localRows, Matrix.mul_apply, Fin.sum_univ_three,
      eq_comm]

omit [DecidableEq E] in
/-- The actual six-by-six numerator retains the arbitrary full killed inverse
only through its selected principal block, with the ORIGINAL direct rate rows. -/
theorem actual_numerator_factor (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (cellTail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (cellHead e)) :
    (physicalB src dst f r).submatrix cell cell =
      localRows (f ∘ cell) (r ∘ cell) *
      ((killed (rateGenerator src dst f r))⁻¹).submatrix w w * U4 := by
  unfold physicalB
  rw [Matrix.submatrix_mul _ _ cell id cell Function.bijective_id,
      Matrix.submatrix_mul _ _ cell id id Function.bijective_id]
  simp only [Matrix.submatrix_id_id]
  rw [selected_hidden_rate src dst f r cell w hs hd,
      selected_hidden_incidence src dst cell w hs hd]
  calc
    _ = localRows (f ∘ cell) (r ∘ cell) *
        ((injection w).transpose * (killed (rateGenerator src dst f r))⁻¹ * injection w) * U4 := by
      simp only [rateGenerator, Matrix.mul_assoc]
    _ = _ := by rw [injection_green]

lemma star_block (f r : Fin 6 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (localRows f r * T * U4).submatrix star star =
      diagonal (fun i => r (star i)) * T := by
  rw [← kernelMatrix_eq_mul]
  ext i j
  change kernelMatrix (localRows f r * T) (star i) (star j) = _
  rw [kernel_star]
  fin_cases i <;>
    simp [localRows, K4BranchCompleteness.star, Matrix.mul_apply, Fin.sum_univ_three]

lemma chord_block (f r : Fin 6 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (localRows f r * T * U4).submatrix chord star =
      directedRows (f ∘ chord) (r ∘ chord) * T := by
  rw [← kernelMatrix_eq_mul]
  ext i j
  change kernelMatrix (localRows f r * T) (chord i) (star j) = _
  rw [kernel_star]
  fin_cases i <;>
    simp [localRows, chord, directedRows, Matrix.mul_apply, Fin.sum_univ_three]

omit [DecidableEq E] in
/-- Identifying the actual numerator alone identifies all six local normalized
rates; unrelated full exterior operators enter only through T and T'. -/
theorem actual_numerator_identifies_rates
    {n' : ℕ} {E' : Type*} [Fintype E']
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (src' dst' : E' → Fin (n' + 1)) (f' r' : E' → ℝ) (cell' : Fin 6 → E')
    (w' : Fin 3 → Fin n')
    (hs : ∀ e, src (cell e) = vertexMap w (cellTail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (cellHead e))
    (hs' : ∀ e, src' (cell' e) = vertexMap w' (cellTail e))
    (hd' : ∀ e, dst' (cell' e) = vertexMap w' (cellHead e))
    (hT : (((killed (rateGenerator src dst f r))⁻¹).submatrix w w).det ≠ 0)
    (hT' : (((killed (rateGenerator src' dst' f' r'))⁻¹).submatrix w' w').det ≠ 0)
    (hr : ∀ i, r (cell (star i)) ≠ 0)
    (hr' : ∀ i, r' (cell' (star i)) ≠ 0)
    (hB : (physicalB src' dst' f' r').submatrix cell' cell' =
      (physicalB src dst f r).submatrix cell cell) :
    f' (cell' 3) / r' (cell' 0) = f (cell 3) / r (cell 0) ∧
    r' (cell' 3) / r' (cell' 1) = r (cell 3) / r (cell 1) ∧
    f' (cell' 4) / r' (cell' 0) = f (cell 4) / r (cell 0) ∧
    r' (cell' 4) / r' (cell' 2) = r (cell 4) / r (cell 2) ∧
    f' (cell' 5) / r' (cell' 1) = f (cell 5) / r (cell 1) ∧
    r' (cell' 5) / r' (cell' 2) = r (cell 5) / r (cell 2) := by
  rw [actual_numerator_factor src dst f r cell w hs hd,
      actual_numerator_factor src' dst' f' r' cell' w' hs' hd'] at hB
  have hg := congrArg (fun X : EdgeMatrix => X.submatrix star star) hB
  have hf := congrArg (fun X : EdgeMatrix => X.submatrix chord star) hB
  rw [star_block, star_block] at hg
  rw [chord_block, chord_block] at hf
  have h := equal_blocks_normalized_rates
    (f ∘ cell ∘ chord) (r ∘ cell ∘ chord) (fun i => r (cell (star i)))
    (f' ∘ cell' ∘ chord) (r' ∘ cell' ∘ chord) (fun i => r' (cell' (star i)))
    _ _ hT hT' hr hr' hg hf
  simpa [chord, K4BranchCompleteness.star, Function.comp_def] using h

end
end CXS6106n.PartialLocalFactors
