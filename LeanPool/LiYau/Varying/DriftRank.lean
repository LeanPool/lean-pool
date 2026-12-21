/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Drift

/-! # Bracket rank of the divergence lift -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (A i))

theorem drift_word (V : ι → VectorForm.Field J E) (w : Word ι) (x : E) :
    coordinateWord (drift V h) (w.relabel Sum.inl) (x,0) = (coordinateWord V w x,0) := by
  let R := ContinuousLinearMap.inl ℝ E ℝ
  have g (a : Word ι) : Differentiable ℝ (coordinateWord V a) :=
    (contMDiff_vectorSpace_iff_contDiff.mp (a.eval V).property).differentiable (by simp)
  have f (x : E) (a : Word ι) (k : ∀ y, coordinateWord (drift V h) (a.relabel Sum.inl) (y,0) =
      (coordinateWord V a y,0)) (v : E) :
      fderiv ℝ (coordinateWord (drift V h) (a.relabel Sum.inl)) (x,0) (v,0) =
        R (fderiv ℝ (coordinateWord V a) x v) := by
    let W := coordinateWord (drift V h) (a.relabel Sum.inl)
    have d : ContDiff ℝ ∞ W := contMDiff_vectorSpace_iff_contDiff.mp
      ((a.relabel Sum.inl).eval (drift V h)).property
    have e : W ∘ R = R ∘ coordinateWord V a := funext k
    have j := ((d.differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt).fderiv
    rw [e,(R.hasFDerivAt.comp x (g a x).hasFDerivAt).fderiv] at j
    exact congrArg (fun T : E →L[ℝ] E × ℝ => T v) j.symm
  induction w generalizing x with
  | leaf i =>
    change (_,vertical (A:=A) V i x * 0) = _
    rw [mul_zero]
    rfl
  | bracket a w i j =>
    rw [Word.relabel,coordinate_bracket,coordinate_bracket,i,j,f x _ j,f x _ i,← map_sub]
    rfl

theorem drift_rank (b : BracketRank V x) : BracketRank (drift V h) (x,0) := by
  let S := Submodule.span ℝ (range (fun w => coordinateWord (drift V h) w (x,0)))
  let R : E →ₗ[ℝ] E × ℝ := LinearMap.inl ℝ E ℝ
  have a : ⊤ ≤ S.comap R := by
    have m : Submodule.span ℝ (range (fun w => coordinateWord V w x)) = ⊤ :=
      bracketRank_iff.mp b
    rw [← m]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span ⟨_,drift_word h V w x⟩
  apply bracketRank_iff.mpr
  change S = ⊤
  apply top_unique
  rintro ⟨v,t⟩ _
  have m : (v,0) ∈ S := a (show v ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
  have n : ((0:E),1) ∈ S := Submodule.subset_span ⟨.leaf (.inr ()),rfl⟩
  simpa using S.add_mem m (S.smul_mem t n)
end
end LiYau.Varying
