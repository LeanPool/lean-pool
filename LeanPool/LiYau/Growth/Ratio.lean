/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalized translates with uniformly controlled growth on expanding balls -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [MetricSpace X] [Group X] [IsIsometricSMul X X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem translate {C d : ℝ} (hd : 0 ≤ d) (f : X → ℝ) (p : 0 < f 1)
    (h : ∀ x, f x ≤ C * (1 + dist x 1) ^ d) (R : ℝ) (hr : 1 ≤ R) :
    ∃ x, 0 < f x ∧ ∀ y, dist y 1 ≤ R → f (y*x) ≤ 2 * 2^d * f x := by
  let g := fun x => f x / (R + dist x 1)^d
  have r : 0 < R := zero_lt_one.trans_le hr
  have a : 0 < C := by simpa using p.trans_le (h 1)
  have b : BddAbove (range g) := by
    refine ⟨C,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (div_le_iff₀ (by positivity : 0 < (R+dist x 1)^d)).mpr
      ((h x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hd) a.le))
  have s : 0 < sSup (range g) := (show 0 < g 1 by unfold g; positivity).trans_le
    (le_csSup b (mem_range_self 1))
  obtain ⟨_,⟨x,rfl⟩,q⟩ := exists_lt_of_lt_csSup (range_nonempty g) (half_lt_self s)
  have j : 0 < g x := (half_pos s).trans q
  have e : 0 < f x := (div_pos_iff_of_pos_right (by positivity : 0 < (R+dist x 1)^d)).mp j
  refine ⟨x,e,fun y hy => ?_⟩
  have l : g (y*x) ≤ 2*g x := (le_csSup b (mem_range_self _)).trans (by linarith)
  have m : R+dist (y*x) 1 ≤ 2*(R+dist x 1) := by
    have i : dist (y*x) y = dist x 1 := by simpa using dist_mul_left y x 1
    linarith [dist_triangle (y*x) y 1,dist_nonneg (x:=x) (y:=1)]
  refine ((div_le_iff₀ (by positivity : 0 < (R+dist (y*x) 1)^d)).mp l).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) m hd)
    (by positivity : 0 ≤ 2*g x)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  unfold g
  have w : 0 < (R+dist x 1)^d := by positivity
  apply le_of_eq
  field_simp

end Growth
end
end LiYau
