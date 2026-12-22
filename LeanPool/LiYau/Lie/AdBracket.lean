/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.RightChart

/-! # The derivative of the adjoint representation is the Lie bracket -/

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

theorem adjoint_difference (v w : GroupLieAlgebra I X) :
    infinitesimal v (ι₁ w) =
      fderiv ℝ (field w) o (ι₁ v) - fderiv ℝ (field v) o (ι₁ w) := by
  let f := fun x : X => Ad I x (ι₁ w)
  let A := f ∘ (φ).symm
  have b : ContMDiffAt 𝓘(ℝ,E) I ∞ (φ).symm o :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _)
  have c : ContMDiff I 𝓘(ℝ,E) ∞ f := smooth_action _
  have d : DifferentiableAt ℝ A o :=
    ((c _).comp o b).contDiffAt.differentiableAt (by simp)
  have e : A o = ι₁ w := by
    unfold A f
    rw [Function.comp_apply,(φ).left_inv (mem_extChartAt_source _),Ad_one]
    rfl
  have h := mixed (product_smooth (I:=I) (X:=X)) right_id d
    (by rw [e]; exact right_left w) (ι₁ v)
  rw [e] at h
  rw [(field_partial w).fderiv_eq,(field_partial v).fderiv_eq,← h]
  exact (derivative ((c 1).mdifferentiableAt (by simp)) v).symm

theorem bracket_formula (v w : GroupLieAlgebra I X) :
    ι₁ ⁅v,w⁆ = fderiv ℝ (field w) o (ι₁ v) - fderiv ℝ (field v) o (ι₁ w) := by
  rw [GroupLieAlgebra.bracket_def]
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id ℝ E).inverse
    (lieBracketWithin ℝ (field v) (field w) ((φ).symm ⁻¹' univ ∩ range I) o) = _
  rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    preimage_univ, univ_inter, I.range_eq_univ]
  unfold lieBracketWithin
  rw [fderivWithin_univ,fderivWithin_univ,field_one,field_one]

theorem infinitesimal_eq_bracket (v w : GroupLieAlgebra I X) :
    infinitesimal v (ι₁ w) = ι₁ ⁅v,w⁆ :=
  (adjoint_difference v w).trans (bracket_formula v w).symm

end Bracket
end Horizontal
end
end LiYau
