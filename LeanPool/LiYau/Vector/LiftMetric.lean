/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LiftTravel

/-! # Product accessibility and the control-distance projection -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ, E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)
variable [Fintype ι] [Fintype β]

omit [FiniteDimensional ℝ E] in
theorem Accessible.lift (a : Accessible V) (b : Submodule.span ℝ (range D) = ⊤) :
    Accessible (liftSystem V D) := by
  intro x r p
  have c := constantFrame_accessible D b
  filter_upwards [(continuous_fst.tendsto x).eventually (a x.1 _ (half_pos p)),
    (continuous_snd.tendsto x).eventually (c x.2 _ (half_pos p))] with y i j
  obtain ⟨s,u,h⟩ := i
  obtain ⟨t,v,g⟩ := j
  exact ⟨_,(add_lt_add u v).trans_eq (add_halves r),(h.lift_first D x.2).join
    (g.lift_second V y.1)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Accessible.project (a : Accessible (liftSystem V D)) (x y : E × F) :
    duration V x.1 y.1 ≤ duration (liftSystem V D) x y := by
  apply (a.infimum x y).2
  intro r h
  exact (Travel.project h).lower

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Accessible.project_cylinder (a : Accessible (liftSystem V D)) (x : E × F)
    (t R : ℝ) :
    MapsTo (fun q : ℝ × (E × F) => (q.1,q.2.1)) (travelCylinder (liftSystem V D) t x R)
      (travelCylinder V t x.1 R) :=
  fun q h => ⟨h.1,(a.project x q.2).trans h.2⟩

end
end LiYau.VectorForm
