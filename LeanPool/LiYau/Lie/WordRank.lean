/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Word

/-! # Surjectivity of the differential of a finite horizontal word -/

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


variable {κ : Type*} [Fintype κ]
/-- The initial velocity of a curve in the identity chart. -/
def initial (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X]
    [ChartedSpace H X] [Group X] (γ : ℝ → X) : E :=
  deriv (extChartAt I (1:X) ∘ γ) 0

theorem word_rank (g : κ → ℝ → X) (p : 0 < r)
    (h : ∀ i, ArcBudget V (g i) r)
    (b : Submodule.span ℝ (range (fun i => initial I (g i))) = ⊤) :
    RegularEndpoint V (κ → ℝ) ((Fintype.card κ + 1:ℝ)*r) := by
  classical
  obtain ⟨P,u,c,l,_,k⟩ := path_word Finset.univ g p h
  refine ⟨P,0,c,?_,k⟩
  let f := extChartAt I (P 0) ∘ P
  have a : ContDiffAt ℝ 1 f 0 :=
    ((contMDiffAt_extChartAt (I:=I) (x:=P 0)).comp 0 c).contDiffAt
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← b]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let j := ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) i
  have q := (a.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (j.hasFDerivAt.hasDerivAt) (map_zero j).symm
  have z : f ∘ j = extChartAt I (1:X) ∘ g i := by
    ext t
    simp only [f,Function.comp_apply,u,j,ContinuousLinearMap.single_apply,l i (Finset.mem_univ _)]
  exact ⟨j 1,by simpa only [z,initial] using! q.deriv.symm⟩

omit [Fintype κ] in
theorem accessible_of_arcs [Finite κ] [FiniteDimensional ℝ E] [IsTopologicalGroup X]
    (h : ∀ r > 0, ∃ g : κ → ℝ → X, (∀ i, ArcBudget V (g i) r) ∧
      Submodule.span ℝ (range (fun i => initial I (g i))) = ⊤) : Accessible V := by
  let _ := Fintype.ofFinite κ
  apply accessible_of_endpoints (F:=κ → ℝ)
  intro r hr
  let b : ℝ := Fintype.card κ + 1
  have q : 0 < b := by unfold b; positivity
  obtain ⟨g,j,k⟩ := h _ (div_pos hr q)
  have m : RegularEndpoint V (κ → ℝ) (b*(r/b)) := word_rank g (div_pos hr q) j k
  rwa [mul_div_cancel₀ _ q.ne'] at m

end Horizontal
end
end LiYau
