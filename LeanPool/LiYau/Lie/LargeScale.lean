/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Tower

/-! # Blow-down of the descending filtration in reciprocal radius -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
variable {N : ℕ}
local notation "U" => layers V N
variable (W : Weights (layers V N))
omit [Fintype ι] [I.Boundaryless]


theorem level_le (i : κ) : W.level i ≤ N := by
  by_contra! h
  have j := W.vanishes N (W.B i) (by simp [layers,tower]) i h
  simp at j

/-- The inverse-power normalization of the weight dilation at the indicated scale. -/
def scale (t : ℝ) : Op := (t^(N+2))⁻¹ • W.scale t
theorem scale_apply (t : ℝ) (v : E) : scale W t v = (t^(N+2))⁻¹ • W.scale t v := rfl

theorem scale_mul (r s : ℝ) (v : E) :
    scale W r (scale W s v) = scale W (r*s) v := by
  simp only [scale_apply,map_smul,W.scale_mul,smul_smul,mul_pow,
    mul_inv]
  rw [mul_comm (s ^ (N+2))⁻¹]

theorem cancel (p : t ≠ 0) (v : E) : scale W t (scale W t⁻¹ v) = v := by
  rw [scale_mul,mul_inv_cancel₀ p]
  simp [scale,W.scale_one]

theorem cancel' (p : t ≠ 0) (v : E) : scale W t⁻¹ (scale W t v) = v := by
  rw [scale_mul,inv_mul_cancel₀ p]
  simp [scale,W.scale_one]

theorem vector (p : t ≠ 0) (v : E) : scale W t (W.normalized N t v) = t⁻¹ • v := by
  rw [scale_apply,W.normalized_eq
    (show v ∈ U N by simp [layers,tower]) p,W.cancel p,smul_smul,
    pow_succ _ (N+1),mul_inv, mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ p),one_mul]

/-- The normalized bracket action of a generator on the individual weight spaces. -/
def down (i : ι) (t : ℝ) : Op :=
  ∑ j, (W.B.coord j).toContinuousLinearMap.smulRight
    (W.normalized (W.level j-1) t (bracketOp (V i) (W.B j)))

theorem down_continuous (i : ι) : Continuous (down W i) := by
  unfold down
  apply continuous_finsetSum
  intro j _
  have l := W.normalized_continuous (W.level j-1)
  fun_prop

theorem down_basis (i : ι) (t : ℝ) (j : κ) :
    down W i t (W.B j) = W.normalized (W.level j-1) t (bracketOp (V i) (W.B j)) := by
  simp [down,Module.Basis.coord_apply,Finsupp.single_apply,ite_smul]

variable (nil : tower V (N + 1) = ⊥)
include nil

theorem down_apply (i : ι) (p : t ≠ 0) (v : E) :
    down W i t v = t⁻¹ • W.scale t⁻¹ (bracketOp (V i) (W.scale t v)) := by
  suffices down W i t = t⁻¹ • ((W.scale t⁻¹).comp ((bracketOp (V i)).comp (W.scale t))) by
    rw [this];rfl
  apply ContinuousLinearMap.coe_injective
  apply W.B.ext
  intro j
  change down W i t (W.B j) = t⁻¹ • W.scale t⁻¹ (bracketOp (V i) (W.scale t (W.B j)))
  rw [down_basis,W.scale_basis,map_smul,map_smul,smul_smul,pow_succ,
    mul_left_comm,inv_mul_cancel₀ p,mul_one]
  have h := tower_step (N-W.level j) i (W.mem j)
  rcases Nat.eq_zero_or_pos (W.level j) with a|a
  · rw [a,Nat.sub_zero,nil,Submodule.mem_bot] at h
    simp [h]
  have l := level_le W j
  rw [show N-W.level j+1 = N-(W.level j-1) by omega] at h
  rw [W.normalized_eq (show bracketOp (V i) (W.B j) ∈ U (W.level j-1) from h) p,
    Nat.sub_add_cancel a,map_smul]

theorem intertwines (i : ι) (p : t ≠ 0) :
    bracketOp (V i) * scale W t = scale W t * (t • down W i t) := by
  ext v
  change bracketOp (V i) (scale W t v) = scale W t (t • down W i t v)
  rw [down_apply W nil i p,smul_inv_smul₀ p,scale_apply,
    scale_apply,W.cancel p,map_smul]

end Large
end Horizontal
end
end LiYau
