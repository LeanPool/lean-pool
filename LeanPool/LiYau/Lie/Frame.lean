/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WordRank

/-! # Local accessibility of horizontal frames -/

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


omit [LieGroup I ∞ X] in
theorem initial_eq {L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (γ 0)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 L) (j : γ 0 = 1) :
    initial I γ =
      tangentSpaceCastModel I (γ 0) (L (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ))) := by
  have b := h.2
  simp only [mfld_simps,hasFDerivWithinAt_univ] at b
  unfold initial
  rw [← j]
  exact b.hasDerivAt.deriv

omit [LieGroup I ∞ X] in
theorem initial_velocity (h : Velocity V γ 0 a) (j : γ 0 = 1) :
    initial I γ = tangentSpaceCastModel I (1:X) (∑ i, a i • V i) := by
  rw [initial_eq h j]
  change tangentSpaceCastModel I (γ 0) ((1:ℝ) • mulInvariantVectorField (∑ i, a i • V i) (γ 0)) = _
  rw [one_smul,j]
  unfold mulInvariantVectorField
  rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem frame_arc (V : ι → GroupLieAlgebra I X) (i : ι) (p : 0 < r) :
    ∃ γ, ArcBudget V γ r ∧ initial I γ = tangentSpaceCastModel I (1:X) (V i) := by
  classical
  let b := fun j => if i = j then (1:ℝ) else 0
  have l : ∑ j, b j ^ 2 ≤ 1 := by simp [b,ite_pow]
  obtain ⟨γ,j,h⟩ := curve V b 1
  refine ⟨γ,⟨j,regular_arc h,by simpa [j] using arc_budget h l p⟩,?_⟩
  rw [initial_velocity h.self_of_nhds j]
  simp [b,ite_smul]

theorem accessible_frame [IsTopologicalGroup X]
    (b : Submodule.span ℝ (range V) = ⊤) : Accessible V := by
  apply accessible_of_arcs (κ:=ι)
  intro r p
  choose g h e using fun i => frame_arc V i p
  refine ⟨g,h,?_⟩
  simp only [e]
  let L := (tangentSpaceCastModel I (1:X)).toLinearEquiv.toLinearMap
  have j : range (fun i => L (V i)) = L '' range V := (range_comp L V)
  change Submodule.span ℝ (range fun i => L (V i)) = ⊤
  rw [j,← Submodule.map_span,b,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (tangentSpaceCastModel I (1:X)).surjective

end Horizontal
end
end LiYau
