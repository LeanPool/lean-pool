/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Section
public import LeanPool.LiYau.Lie.Nilshadow

/-! # Compact perfect Levi sections from a polynomial adjoint bound -/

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
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

open Levi
local notation "adG" => adjointDerivative I X

theorem ad_word (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] (l : List (ℝ × E)) :
    ∃ x : X, Levi.word (adjointDerivative I X) l = adjointHom I X x := by
  induction l with
  | nil => exact ⟨1,(map_one _).symm⟩
  | cons p l ih =>
    obtain ⟨t,v⟩ := p
    obtain ⟨x,j⟩ := ih
    obtain ⟨y,e⟩ := ad_flow I X v t
    exact ⟨y*x,by rw [word_cons,j,e,map_mul]⟩

theorem levi_flag (t : adFlag I X (Module.finrank ℝ E) = ⊤) :
    Levi.Flag (adjointDerivative I X) (lowering I X) (adFlag I X) (Module.finrank ℝ E) := by
  refine ⟨adjoint_skew I X,ad_derivation I X,rfl,Growth.flag_mono _,t,fun n => ?_,?_,
    fun _ i => i⟩
  · refine ⟨fun i _ => adFlag_deriv _ i,fun i _ => adFlag_deriv _ i,fun w j => ?_⟩
    obtain ⟨C,c⟩ := adFlag_bound j
    refine ⟨C,fun l => ?_⟩
    obtain ⟨x,e⟩ := ad_word I X l
    rw [e]
    exact c x
  · refine ⟨fun _ _ _ => by trivial,fun i _ => lowering_ideal i,fun w _ => ?_⟩
    obtain ⟨C,c⟩ := lowering_bounded I X w
    refine ⟨C,fun l => ?_⟩
    obtain ⟨x,e⟩ := ad_word I X l
    rw [e]
    exact c x

theorem levi_section (t : adFlag I X (Module.finrank ℝ E) = ⊤) :
    ∃ (D : Submodule ℝ E) (K : Submodule ℝ D)
      (B : K →L[ℝ] K →L[ℝ] K) (q : E →L[ℝ] K) (g : K →L[ℝ] E),
        Levi.Section (adjointDerivative I X) (lowering I X) B q g :=
  (levi_flag t).section_exists

end Horizontal
end
end LiYau
