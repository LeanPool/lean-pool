/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.ScaleWord

/-! # Smooth joint evaluation of words for arbitrary parameter universes -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem partial_joint {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → E → F} (c : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun z : Z × E => fderiv ℝ (f z.1) z.2) := by
  let L := ContinuousLinearMap.inr ℝ Z E
  have g : (fun z : Z × E => fderiv ℝ (f z.1) z.2) =
      fun z => (fderiv ℝ f.uncurry z).comp L := by
    funext ⟨p,x⟩
    exact ((c.differentiable (by simp) _).hasFDerivAt.comp (f:=fun y => (p,y)) x
      ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hasFDerivAt_id _))).fderiv
  rw [g]
  exact (c.fderiv_right (by simp)).clm_comp contDiff_const


theorem eval_joint (c : ∀ i, ContDiff ℝ ∞ (fun z : (P) × (D) => ((Y z.1 i).val z.2 : D)))
    (w : Word ι) : ContDiff ℝ ∞ (fun z : (P) × (D) => coordinateWord (Y z.1) w z.2) := by
  induction w with
  | leaf i => exact c i
  | bracket u w i j =>
    simp only [coordinate_bracket]
    let g (a : Word ι) := fun p => coordinateWord (Y p) a
    exact ((partial_joint (f:=g w) j).clm_apply i).sub ((partial_joint (f:=g u) i).clm_apply j)
end
end LiYau.Varying
