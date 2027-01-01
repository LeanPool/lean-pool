/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.OffSpectrumThreshold

/-!
# Real-radius three-dimensional grid count

The integer-radius theorem is not by itself a high-energy limit for all
thresholds. The canonical Euclidean ball expands monotonically under
positive rescaling, permitting Mathlib's real-radius lattice count theorem.
-/

@[expose] public section

namespace WeylC19

open Filter Metric Pointwise
open scoped Topology
noncomputable section


/-- Expanding a positive-radius copy of the unit ball cannot remove a
point. This discharges the extra hypothesis of the real-radius grid theorem. -/
theorem unit_integer_ball_nested_scaling :
    ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y →
      x • unitIntegerBall ⊆ y • unitIntegerBall := by
  intro x y hx hxy point hpoint
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rcases hpoint with ⟨u, hu, rfl⟩
  have hratio0 : 0 ≤ x / y := div_nonneg hx.le hy.le
  have hratio1 : x / y ≤ 1 :=
    (div_le_iff₀ hy).2 (by simpa using hxy)
  have hunorm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    change (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 at hu
    simpa only [mem_closedBall_zero_iff] using hu
  have hscaled :
      ‖(WithLp.toLp 2 ((x / y) • u) : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    change ‖(x / y) • (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio0]
    have hmul := mul_le_mul_of_nonneg_left hunorm hratio0
    nlinarith
  have hmem : (x / y) • u ∈ unitIntegerBall := by
    change (WithLp.toLp 2 ((x / y) • u) : EuclideanSpace ℝ (Fin 3)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    simpa only [mem_closedBall_zero_iff] using hscaled
  refine ⟨(x / y) • u, hmem, ?_⟩
  have hmul : y * (x / y) = x := by field_simp [hy.ne']
  simp only [smul_smul, hmul]

/-- The exact three-dimensional ball coefficient holds for arbitrary real
grid radii tending to infinity, rather than only integer radii. -/
theorem unit_integer_ball_real_grid_count_limit :
    Tendsto (fun r : ℝ =>
      (Nat.card ↑(unitIntegerBall ∩
        r⁻¹ • (Submodule.span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) : ℝ) /
        r ^ 3)
      atTop (𝓝 (Real.pi * 4 / 3)) := by
  have hlimit := tendsto_card_div_pow_atTop_volume'
    unitIntegerBall unit_integer_ball_bounded
    unit_integer_ball_measurable unit_integer_ball_frontier_null
    unit_integer_ball_nested_scaling
  simpa only [Fintype.card_fin, unit_integer_ball_volume] using hlimit

end
end WeylC19
