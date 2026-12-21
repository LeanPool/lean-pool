/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Multilinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Row-wise integration of a determinant, expanded using its finite
Leibniz formula. Each permutation term is a product over independent rows. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_det_hasSum {n : ℕ} {ι : Fin n → Type}
    (f : ∀ i, ι i → Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hf : ∀ i j, HasSum (fun b => f i b j) (M i j))
    (hn : ∀ i j, Summable (fun b => ‖f i b j‖)) :
    HasSum (fun b : ∀ i, ι i => (Matrix.of fun i j => f i (b i) j).det) M.det ∧
      Summable (fun b : ∀ i, ι i => ‖(Matrix.of fun i j => f i (b i) j).det‖) := by
  let c (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  let w (σ : Equiv.Perm (Fin n)) (b : ∀ i, ι i) : ℝ :=
    c σ * ∏ i, f i (b i) (σ i)
  have he (A : Matrix (Fin n) (Fin n) ℝ) :
      A.det = ∑ σ : Equiv.Perm (Fin n), c σ * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    rfl
  have hp (σ : Equiv.Perm (Fin n)) := rowTail_prod_hasSum
    (fun i a => f i a (σ i)) (fun i => M i (σ i))
    (fun i => hf i (σ i)) (fun i => hn i (σ i))
  have hs : HasSum (fun b => ∑ σ : Equiv.Perm (Fin n), w σ b) M.det := by
    rw [he M]
    exact hasSum_sum (fun σ _ => (hp σ).1.mul_left (c σ))
  have habs : Summable (fun b => ∑ σ : Equiv.Perm (Fin n), ‖w σ b‖) := by
    apply summable_sum
    intro σ _
    apply ((hp σ).2.mul_left ‖c σ‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro b
    exact norm_mul_le (c σ) (∏ i, f i (b i) (σ i))
  refine ⟨hs.congr_fun (fun b => ?_), habs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)⟩
  · rw [he]
    rfl
  · rw [he]
    exact norm_sum_le _ (fun σ => w σ b)

end KPZDirectedLandscape.TASEP
