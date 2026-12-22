/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import LeanPool.LiYau.Lie.WeightedChart

/-! # Local inverse of weighted product coordinates -/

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
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)

omit [Fintype ι]

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem chart_deriv (i : P 0 = 1) (b : Body I P 0 1) :
    HasFDerivAt (φ ∘ P) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
  have j : MDifferentiableAt I 𝓘(ℝ,E) φ (P 0) := by
    rw [i]
    exact (contMDiffAt_extChartAt (n:=∞)).mdifferentiableAt (by simp)
  have c := (j.comp 0 b.1).hasMFDerivAt.hasFDerivAt
  apply c.congr_fderiv
  ext u
  rw [mfderiv_comp_apply _ j b.1]
  let chartDerivative : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (P 0)
  refine (congrArg chartDerivative (b.2 u)).trans ?_
  dsimp only [chartDerivative]
  erw [i, mfderiv_extChartAt_self]
  unfold mulInvariantVectorField
  rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
  rfl

/-- A chart and its local inverse with their values and derivative at the identity. -/
structure InverseChart (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X]
    [ChartedSpace H X] [Group X] (P : E → X) (Q : X → E) : Prop where
  center : P 0 = 1
  zero : Q 1 = 0
  regular : ContMDiffAt 𝓘(ℝ,E) I 1 P 0
  body : Body I P 0 1
  left : ∀ᶠ u in 𝓝 0, Q (P u) = u
  right : ∀ᶠ x in 𝓝 1, P (Q x) = x
  smooth : ∀ᶠ x in 𝓝 1, MDifferentiableAt I 𝓘(ℝ,E) Q x

omit [I.Boundaryless] in
theorem inverse_exists (i : P 0 = 1) (j : ContMDiffAt 𝓘(ℝ, E) I 1 P 0) (b : Body I P 0 1) :
    ∃ Q, InverseChart I P Q := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f := φ ∘ P
  have e : f 0 = φ 1 := by simp [f,i]
  have c : ContDiffAt ℝ 1 f 0 := by
    have d : ContMDiffAt I 𝓘(ℝ,E) 1 φ (P 0) := by rw [i]; exact contMDiffAt_extChartAt
    exact (d.comp 0 j).contDiffAt
  have k := chart_deriv i b
  have a := c.hasStrictFDerivAt k one_ne_zero
  let g := a.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0
  have d : ContDiffAt ℝ 1 g (f 0) := c.to_localInverse k one_ne_zero
  have l : ∀ᶠ u in 𝓝 0, g (f u) = u := a.eventually_left_inverse
  have r : ∀ᶠ y in 𝓝 (f 0), f (g y) = y := a.eventually_right_inverse
  rw [e] at d r
  have y : g (φ 1) = 0 := by rw [← e];exact l.self_of_nhds
  have q : Tendsto (φ : X → E) (𝓝 1) (𝓝 (φ 1)) := continuousAt_extChartAt _
  refine ⟨g ∘ φ,i,y,j,b,l,?_,?_⟩
  · have w : Tendsto (P ∘ g ∘ φ) (𝓝 1) (𝓝 1) := by
      have m := d.continuousAt.tendsto.comp q
      rw [y] at m
      have t := j.continuousAt.tendsto.comp m
      rwa [i] at t
    filter_upwards [q.eventually r,extChartAt_source_mem_nhds (I:=I) (1:X),
      w.eventually (extChartAt_source_mem_nhds (I:=I) (1:X))] with x hx h m
    exact (φ).injOn m h hx
  filter_upwards [q.eventually (d.eventually (by simp)),extChartAt_source_mem_nhds (I:=I) (1:X)]
    with x h k
  exact (h.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using k))).mdifferentiableAt
    one_ne_zero

end Weighted
end Horizontal
end
end LiYau
