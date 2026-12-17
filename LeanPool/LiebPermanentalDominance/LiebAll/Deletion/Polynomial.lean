/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Integrals

/-!
# The two-deletion inequality on a plane

The diagonal terms are radial moments. Orthogonality reduces the remaining
term to a sum over edges transferring two units of degree between coordinates.
-/

public section

namespace Lieb.Deletion

open MeasureTheory Finset
open scoped ComplexConjugate

/-- The part of the two-coordinate defect that depends only on the radii. -/
@[expose] noncomputable def radial (z : ℝ) (w : Plane) :=
  leftWeight z ^ 2 * (‖w.1‖^2)^2 + rightWeight z ^ 2 * (‖w.2‖^2)^2 -
    8/5 * (leftWeight z * ‖w.1‖^2 + rightWeight z * ‖w.2‖^2) + 3/5

/-- The two-coordinate defect including its cross term. -/
@[expose] noncomputable def kernel (z : ℝ) (w : Plane) :=
  radial z w - 2 * leftWeight z * rightWeight z * (w.1^2 * conj (w.2^2)).re

theorem radial_integral (z : ℝ) (s : Finset Index) (c : Index → ℂ) :
    Integral (fun w => ‖poly s c w‖^2 * radial z w)
      (∑ i ∈ s, weight i * diagonal z i.1 i.2 * ‖c i‖^2) := by
  have h₂ := ((diagonal_integral s c 2 0).mul (leftWeight z ^ 2)).add
    ((diagonal_integral s c 0 2).mul (rightWeight z ^ 2))
  have h₁ := ((diagonal_integral s c 1 0).mul (leftWeight z)).add
    ((diagonal_integral s c 0 1).mul (rightWeight z))
  refine ((h₂.sub (h₁.mul (8/5))).add ((diagonal_integral s c 0 0).mul (3/5))).congr ?_ ?_
  · intro w
    unfold radial
    ring
  · simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [diagonal, weight, Prod.fst_add, Prod.snd_add, add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem polynomial_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (s : Finset Index) (c : Index → ℂ) :
    Integrable (fun w => ‖poly s c w‖^2 * kernel z w) noise ∧
      0 ≤ ∫ w, ‖poly s c w‖^2 * kernel z w ∂noise := by
  have h := (radial_integral z s c).sub (off_integral s c z)
  have he (w : Plane) : ‖poly s c w‖^2 * kernel z w =
      ‖poly s c w‖^2 * radial z w -
        2 * leftWeight z * rightWeight z * (‖poly s c w‖^2 * (w.1^2 * conj (w.2^2)).re) := by
    unfold kernel
    ring
  simp_rw [he]
  exact ⟨h.integrable, h.value.symm ▸ sub_nonneg.mpr (cross_sum_le hz hu c s)⟩

end Lieb.Deletion
