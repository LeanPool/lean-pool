/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketRank

/-! # Equivalent formulations of the bracket condition -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [FiniteDimensional ℝ E]
open VectorField

omit [Fintype ι] in
theorem bracketRank_iff : BracketRank V x ↔
    Submodule.span ℝ (range (fun w : Word ι => (w.eval V).val x)) = ⊤ := by
  classical
  have E' : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  constructor
  · rintro ⟨w,c⟩
    have e := c.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,E'])
    apply top_unique
    rw [← e]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨w i,rfl⟩)
  intro j
  let b := Module.Basis.ofSpan j.ge
  let := Fintype.ofFinite (↥((linearIndepOn_empty ℝ (id : TangentSpace I x
    → TangentSpace I x)).extend
    (empty_subset (range fun w : Word ι => (w.eval V).val x))))
  let f := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans E')
  have k (i : Fin (Module.finrank ℝ E)) :
      ∃ w : Word ι, (w.eval V).val x = b (f.symm i) :=
    Module.Basis.ofSpan_subset j.ge (mem_range_self _)
  choose w h using k
  refine ⟨w,?_⟩
  simp_rw [h]
  exact b.linearIndependent.comp _ f.symm.injective

end VectorForm
end
end LiYau
