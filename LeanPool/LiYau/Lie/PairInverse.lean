/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.PairedFrame
public import LeanPool.LiYau.Lie.LargeLift
public import LeanPool.LiYau.Lie.WeightInverse

/-! # Full frames and their smooth local inverse -/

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
namespace Integration
open Weighted Large
omit [Fintype ι]

variable {S A B : E →L[ℝ] E} {P Q F G : E → X} {u : E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)


theorem pair_exists (l : Preserves I X S) : ∃ P Q, Pair (X:=X) I S 1 P Q := by
  let D := Module.finBasis ℝ E
  have a (s : Finset κ) :
      ∃ P Q, Pair (X:=X) I S (∑ i ∈ s, (D.coord i).toContinuousLinearMap.smulRight (D i)) P Q := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine ⟨fun _ => 1,fun _ => 1,rfl,rfl,contMDiff_const,contMDiff_const,
        body_const _ _,fun z => ⟨0,body_const _ _,?_⟩,fun z => ?_⟩
      · rw [mul_zero]; exact body_const _ _
      rw [inv_one,Ad_one];rfl
    | @insert i s p k =>
      rw [Finset.sum_insert p]
      obtain ⟨P,Q,h⟩ := basic l ((T).symm (D i)) (D.coord i).toContinuousLinearMap
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      obtain ⟨F,G,j⟩ := k
      exact ⟨_,_,h.mul j⟩
  have j : (∑ i, (D.coord i).toContinuousLinearMap.smulRight (D i)) = 1 := by
    ext v
    simp [Module.Basis.coord_apply]
  rw [← j]
  exact a _

local notation "φ" => extChartAt I (1:X)
omit [I.Boundaryless] in
theorem smooth_inverse (i : P 0 = 1) (j : ContMDiffAt 𝓘(ℝ, E) I ∞ P 0) (b : Body I P 0 1) :
    ∃ D : X → E, D 1 = 0 ∧ ContMDiffAt I 𝓘(ℝ,E) ∞ D 1 ∧
      (∀ᶠ x in 𝓝 1, P (D x) = x) ∧ (∀ᶠ x in 𝓝 1, MDifferentiableAt I 𝓘(ℝ,E) D x) := by
  let f := φ ∘ P
  have e : f 0 = φ 1 := by simp [f,i]
  have c : ContDiffAt ℝ ∞ f 0 := by
    have d : ContMDiffAt I 𝓘(ℝ,E) ∞ φ (P 0) := by rw [i]; exact contMDiffAt_extChartAt
    exact (d.comp 0 j).contDiffAt
  have k := chart_deriv i b
  have a := c.hasStrictFDerivAt k (by simp)
  let g := a.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0
  have d : ContDiffAt ℝ ∞ g (f 0) := c.to_localInverse k (by simp)
  have l : ∀ᶠ u in 𝓝 0, g (f u) = u := a.eventually_left_inverse
  have r : ∀ᶠ y in 𝓝 (f 0), f (g y) = y := a.eventually_right_inverse
  rw [e] at d r
  have y : g (φ 1) = 0 := by rw [← e];exact l.self_of_nhds
  have q : Tendsto (φ : X → E) (𝓝 1) (𝓝 (φ 1)) := continuousAt_extChartAt _
  refine ⟨g ∘ φ,y,d.contMDiffAt.comp 1 contMDiffAt_extChartAt,?_,?_⟩
  · have w : Tendsto (P ∘ g ∘ φ) (𝓝 1) (𝓝 1) := by
      have m := d.continuousAt.tendsto.comp q
      rw [y] at m
      have t := j.continuousAt.tendsto.comp m
      rwa [i] at t
    filter_upwards [q.eventually r,extChartAt_source_mem_nhds (I:=I) (1:X),
      w.eventually (extChartAt_source_mem_nhds (I:=I) (1:X))] with x hx h m
    exact (φ).injOn m h hx
  filter_upwards [q.eventually ((d.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)),
    extChartAt_source_mem_nhds (I:=I) (1:X)]
    with x h k
  exact (h.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using k))).mdifferentiableAt
    (by simp)

end Integration
end Horizontal
end
end LiYau
