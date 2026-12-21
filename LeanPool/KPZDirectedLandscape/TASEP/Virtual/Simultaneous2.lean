/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Simultaneous
public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations2
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse2
import LeanPool.KPZDirectedLandscape.TASEP.Layer.PathForward
import Mathlib.Probability.ConditionalProbability

/-! Later row additions preserve the normalized blocks, and the same rebase transports
the terminal moment matrix. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A raw row cannot reach a level strictly earlier than its birth. -/
theorem virtual_raw_before_birth {N : ℕ} {L U : ℤ} (i : Fin N)
    (p : RectanglePoint N L U) (hp : p.1 < i) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ((rectangleB * D⁻¹) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = 0 := by
  let W : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := rectangleW
  have hW (q s : RectanglePoint N L U) (h : W q s ≠ 0) : q.1 < s.1 := by
    by_contra hn
    have hfalse : ¬ (q.1.val + 1 = s.1.val ∧ s.2.val < q.2.val) :=
      fun he => hn (show q.1.val < s.1.val by omega)
    exact h (ite_eq_right hfalse)
  change ((rectangleB * (1 - W)⁻¹) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = 0
  rw [(forward_matrix_inverse Prod.fst W hW).2, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : i = q.1
  · rw [Matrix.sum_apply]
    have hgap (k : ℕ) : p.1.val < q.1.val + k := by
      have hp' : p.1.val < i.val := hp
      rw [h] at hp'
      omega
    have hsum : (∑ k ∈ Finset.range N, (W ^ k) q p) = 0 :=
      Finset.sum_eq_zero fun k _ => forward_matrix_pow_eq_zero_of_level_gap
        Prod.fst W hW k q p (hgap k)
    rw [hsum, mul_zero]
  · rw [rectangleB, ite_eq_right h, zero_mul]

open Classical in
/-- Every processed level already agrees with the final matrix, regardless of how many
later births still need to be processed. -/
theorem virtual_rebase_prefix_mul_raw {N : ℕ} {L U : ℤ} (k : ℕ)
    (i : Fin N) (p : RectanglePoint N L U) (hp : p.1.val < k) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ((virtualRebasePrefix N U k * (rectangleB * D⁻¹)) :
        Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = virtualPolynomial i p.1 p.2.val := by
  let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
  let A : Matrix (Fin N) (RectanglePoint N L U) ℝ := rectangleB * D⁻¹
  change (virtualRebasePrefix N U k * A) i p = virtualPolynomial i p.1 p.2.val
  have hfull : (virtualRebaseMatrix N U * A) i p = virtualPolynomial i p.1 p.2.val :=
    congrArg (fun M : Matrix (Fin N) (RectanglePoint N L U) ℝ => M i p)
      (virtual_rebase_matrix_mul_raw N L U)
  rw [← hfull, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < k
  · rw [virtualRebasePrefix, Matrix.of_apply, ite_eq_left hj]
  · have hlt : p.1 < j := show p.1.val < j.val by omega
    have hzero : A j p = 0 := virtual_raw_before_birth j p hlt
    rw [hzero, mul_zero, mul_zero]

open Classical in
/-- The same matrix that rebases all transfer blocks acts on the terminal moments. -/
theorem virtual_rebase_matrix_mul_moment (N : ℕ) (L U : ℤ) (g : ℤ → Fin N → ℝ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    let A : Matrix (Fin N) (RectanglePoint N L U) ℝ := rectangleB * D⁻¹
    let Q : Matrix (Fin N) (RectanglePoint N L U) ℝ :=
      Matrix.of fun i p => virtualPolynomial i p.1 p.2.val
    virtualRebaseMatrix N U * (A * rectangleC g) = Q * rectangleC g := by
  dsimp only
  rw [← Matrix.mul_assoc, virtual_rebase_matrix_mul_raw]

end KPZDirectedLandscape.TASEP
