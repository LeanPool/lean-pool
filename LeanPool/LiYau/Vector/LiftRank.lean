/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LiftDivergence

/-! # Preservation of the bracket condition under addition of constant directions -/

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
open VectorField

theorem coordinate_bracket (V : ι → Field J E) (u w : Word ι) (x : E) :
    coordinateWord V (.bracket u w) x =
      fderiv ℝ (coordinateWord V w) x (coordinateWord V u x) -
      fderiv ℝ (coordinateWord V u) x (coordinateWord V w x) := by
  change mlieBracket J (u.eval V).val (w.eval V).val x = _
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change lieBracketWithin ℝ (coordinateWord V u) (coordinateWord V w) univ x = _
  rw [lieBracketWithin_univ]
  rfl

theorem lift_word (V : ι → Field J E) (D : β → F) (w : Word ι) (z : E × F) :
    coordinateWord (liftSystem V D) (w.relabel Sum.inl) z = (coordinateWord V w z.1,0) := by
  have g (a : Word ι) : Differentiable ℝ (coordinateWord V a) :=
    (contMDiff_vectorSpace_iff_contDiff.mp (a.eval V).property).differentiable (by simp)
  induction w generalizing z with
  | leaf i => rfl
  | bracket u w i j =>
    rw [Word.relabel,coordinate_bracket,coordinate_bracket,funext i,funext j,
      (lift_differential (z:=z) (g w z.1)).fderiv,(lift_differential (z:=z) (g u z.1)).fderiv]
    simp

theorem BracketRank.lift {x : E} (h : BracketRank V x) (y : F)
    (b : Submodule.span ℝ (range D) = ⊤) : BracketRank (liftSystem V D) (x,y) := by
  let S := Submodule.span ℝ (range (fun w => coordinateWord (liftSystem V D) w (x,y)))
  let L : E →ₗ[ℝ] E × F := LinearMap.inl ℝ E F
  let R : F →ₗ[ℝ] E × F := LinearMap.inr ℝ E F
  have a : ⊤ ≤ S.comap L := by
    have m : Submodule.span ℝ (range (fun w => coordinateWord V w x)) = ⊤ :=
      bracketRank_iff.mp h
    rw [← m]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span ⟨_,lift_word V D w (x,y)⟩
  have c : ⊤ ≤ S.comap R := by
    rw [← b]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨.leaf (.inr j),rfl⟩
  apply bracketRank_iff.mpr
  change S = ⊤
  apply top_unique
  rintro ⟨v,t⟩ _
  have m : (v,0) ∈ S := a (show v ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
  have n : (0,t) ∈ S := c (show t ∈ (⊤ : Submodule ℝ F) from Submodule.mem_top)
  simpa using S.add_mem m n

end
end LiYau.VectorForm
