/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ProductChart

/-! # Invariant vector fields in product coordinates -/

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


open VectorField
namespace Bracket
variable [I.Boundaryless]
omit [Fintype ι]
local notation "φ" => extChartAt I (1:X)
local notation "o" => (extChartAt I (1:X)) 1
local notation "ι₁" => tangentSpaceCastModel I (1:X)

/-- The coordinate representative of a left-invariant field in the identity chart. -/
def field (v : GroupLieAlgebra I X) (z : E) : E :=
  mpullbackWithin 𝓘(ℝ,E) I (φ).symm (mulInvariantVectorField v) (range I) z

omit [I.Boundaryless] in
theorem field_eq (v : GroupLieAlgebra I X) {z : E} (k : z ∈ (φ).target) :
    field v z = mvfderiv I φ ((φ).symm z) (mulInvariantVectorField v ((φ).symm z)) := by
  have e := ContinuousLinearMap.inverse_eq
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt k)
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm k)
  unfold field
  rw [mpullbackWithin_apply,e]
  rfl

omit [I.Boundaryless] in
theorem field_one (v : GroupLieAlgebra I X) : field v o = ι₁ v := by
  rw [field_eq v ((φ).map_source (mem_extChartAt_source _)),(φ).left_inv (mem_extChartAt_source _)]
  unfold mvfderiv mulInvariantVectorField
  rw [mfderiv_extChartAt_self,show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
  rfl

theorem near_deriv :
    ∀ᶠ z : E in 𝓝 o, z ∈ (φ).target ∧ DifferentiableAt ℝ (product I X) (o,z) ∧
      DifferentiableAt ℝ (product I X) (z,o) := by
  have c := (product_smooth (I:=I) (X:=X)).of_le (m:=1) (by simp) |>.eventually (by simp)
  have l : Tendsto (fun z : E => (o,z)) (𝓝 o) (𝓝 (o,o)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have r : Tendsto (fun z : E => (z,o)) (𝓝 o) (𝓝 (o,o)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [extChartAt_target_mem_nhds (I:=I) (1:X),l.eventually c,r.eventually c]
    with z i j k
  exact ⟨i,j.differentiableAt one_ne_zero,k.differentiableAt one_ne_zero⟩

theorem field_partial (v : GroupLieAlgebra I X) :
    field v =ᶠ[𝓝 o] fun z => fderiv ℝ (product I X) (z,o) (0,ι₁ v) := by
  filter_upwards [near_deriv (I:=I) (X:=X)] with z hz
  let x := (φ).symm z
  have k : MDifferentiableAt I 𝓘(ℝ,E) φ x :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa [x] using (φ).map_target hz.1)).mdifferentiableAt (by simp)
  have b : MDifferentiableAt I I (x * ·) 1 :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have q : MDifferentiableAt I 𝓘(ℝ,E) φ (x * 1) := by rwa [mul_one]
  rw [partial_left hz.2.2,derivative (q.comp 1 b),mvfderiv_comp_apply _ q b,
    field_eq v hz.1]
  rw [mul_one]
  rfl

end Bracket
end Horizontal
end
end LiYau
