/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import LeanPool.LiYau.Lie.ScaledArc

/-! # Complete horizontal flows by uniform existence time -/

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
open Weighted


/-- A full integral curve of the invariant field starting at the identity. -/
def Line (v : GroupLieAlgebra I X) (γ : ℝ → X) : Prop :=
  γ 0 = 1 ∧ ∀ t, Moves v γ t

omit [Fintype ι] in
theorem line_exists (v : GroupLieAlgebra I X) : ∃ γ, Line v γ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
  have j := (contMDiff_mulInvariantVectorField v).of_le (show 1 ≤ minSmoothness ℝ 2 by simp)
  obtain ⟨γ,i,k⟩ := flow_exists v
  obtain ⟨ε,p,q⟩ := Metric.mem_nhds_iff.mp k
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn j p _ 1
  intro x
  refine ⟨fun s => x*γ s,by simp [i],fun s hs => ?_⟩
  have a : Moves v γ s := q (by simpa [mem_ball,Real.dist_eq,abs_lt] using hs)
  have b := (leftD (I:=I) x (γ s)).hasMFDerivAt.comp s a
  apply b.hasMFDerivWithinAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  change mfderiv I I (x * ·) (γ s) (scalar • mulInvariantVectorField v (γ s)) =
    scalar • mulInvariantVectorField v (x * γ s)
  rw [map_smul, frame_left]

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem regular_at (h : ∀ᶠ t in 𝓝 t, Velocity V γ t a) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
  regular_velocity h


omit [I.Boundaryless] [FiniteDimensional ℝ E] [Fintype ι] in
theorem Line.regular (h : Line v γ) (t : ℝ) : ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ t := by
  apply regular_at (V:=fun _ : Fin 1 => v) (a:=fun _ => 1)
  exact Eventually.of_forall fun s => by simpa [Velocity,Moves] using h.2 s

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem Line.travel {i : ι} (h : Line (V i) γ) (t : ℝ) : Travel V 1 (γ t) |t| := by
  classical
  let a := fun j => if i = j then (1:ℝ) else 0
  have b : ∑ j, a j ^ 2 ≤ 1 := by simp [a,ite_pow]
  have k (s : ℝ) : Velocity V γ s a := by
    simpa [Velocity,Moves,a,ite_smul] using h.2 s
  have j (s : ℝ) : Velocity V (fun w => γ (-w)) s (-a) := by
    simpa using (Velocity.reverse (r:=0) (t:=s) (k (0-s)))
  rcases le_total 0 t with l|l
  · rw [abs_of_nonneg l,← h.1]
    exact Travel.arc l (fun s _ => (HasMFDerivAt.continuousAt (k s)).continuousWithinAt)
      (fun s _ => ⟨a,b,k s⟩)
  have m := Travel.arc (V:=V) (γ:=fun w => γ (-w)) (neg_nonneg.mpr l)
    (fun s _ => (HasMFDerivAt.continuousAt (j s)).continuousWithinAt)
    (fun s _ => ⟨-a,by simpa using b,j s⟩)
  simpa [abs_of_nonpos l,h.1] using m

end Large
end Horizontal
end
end LiYau
