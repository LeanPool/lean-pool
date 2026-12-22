/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import LeanPool.LiYau.Lie.Duration

/-! # Accessibility from finite-dimensional families of subunit paths -/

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


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ E]

/-- The endpoint map of paths with a common strict time budget has full rank. -/
def RegularEndpoint (V : ι → GroupLieAlgebra I X) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (r : ℝ) : Prop :=
  ∃ (P : F → X) (u : F), ContMDiffAt 𝓘(ℝ,F) I 1 P u ∧
    Function.Surjective (fderiv ℝ (extChartAt I (P u) ∘ P) u) ∧
    ∀ᶠ w in 𝓝 u, ∃ s < r, Travel V 1 (P w) s

omit [LieGroup I ∞ X] in
theorem RegularEndpoint.interior (h : RegularEndpoint V F r) :
    ∃ x : X, ∀ᶠ y in 𝓝 x, ∃ s < r, Travel V 1 y s := by
  obtain ⟨P,u,c,j,k⟩ := h
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := extChartAt I (P u)
  have a : ContDiffAt ℝ 1 (e ∘ P) u :=
    ((contMDiffAt_extChartAt (I:=I) (x:=P u)).comp u c).contDiffAt
  have d := a.hasStrictFDerivAt (a.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have l := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr j)
  have g : ∀ᶠ w in 𝓝 u, P w ∈ e.source :=
    c.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have q := image_mem_map (m:=e ∘ P) (g.and k)
  rw [l] at q
  refine ⟨P u,?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I:=I) (P u),
    (continuousAt_extChartAt (I:=I) (P u)).preimage_mem_nhds q] with y hy i
  obtain ⟨w,⟨b,m⟩,z⟩ := i
  rwa [← e.injOn b hy z]

variable [IsTopologicalGroup X]
theorem RegularEndpoint.near (h : RegularEndpoint V F r) :
    ∀ᶠ y in 𝓝 (1:X), ∃ s < 2*r, Travel V 1 y s := by
  obtain ⟨x,i⟩ := h.interior
  obtain ⟨s,p,k⟩ := i.self_of_nhds
  have l : Tendsto (fun y => x*y) (𝓝 (1:X)) (𝓝 x) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun y : X => x*y)).tendsto 1
  filter_upwards [l.eventually i] with y j
  obtain ⟨t,q,b⟩ := j
  exact ⟨s+t,by linarith,by simpa using (k.reverse.join b).shift x⁻¹⟩

theorem accessible_of_endpoints (h : ∀ r > 0, RegularEndpoint V F r) : Accessible V := by
  intro r p
  simpa [show 2*(r/2) = r by ring] using (h (r/2) (by positivity)).near

end Horizontal
end
end LiYau
