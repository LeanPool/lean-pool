/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedFormula

/-! # Related vector fields have related brackets without an inverse -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace Graded
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem related_derivative {φ : E → F} (c : ContDiff ℝ ∞ φ)
    {A : E → E} {B : F → F} (u : ContDiff ℝ ∞ A) (v : ContDiff ℝ ∞ B)
    (e : ∀ x, fderiv ℝ φ x (A x) = B (φ x)) (x h : E) :
    fderiv ℝ φ x (fderiv ℝ A x h) + fderiv ℝ (fderiv ℝ φ) x h (A x) =
      fderiv ℝ B (φ x) (fderiv ℝ φ x h) := by
  have g := ((c.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero x).hasFDerivAt.clm_apply
    (u.differentiable (by simp) x).hasFDerivAt
  have j := (v.differentiable (by simp) (φ x)).hasFDerivAt.comp x
    (c.differentiable (by simp) x).hasFDerivAt
  have k : (fun y => fderiv ℝ φ y (A y)) = B ∘ φ := funext e
  have r := g.fderiv
  rw [k,j.fderiv] at r
  exact DFunLike.congr_fun r.symm h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ι : Type*} {U : ι → Field 𝓘(ℝ, E) E} {Y : ι → Field 𝓘(ℝ, F) F} {φ : E → F}

theorem related_word (g : ScaledMap U Y φ 1) (u : Word ι) (x : E) :
    fderiv ℝ φ x (coordinateWord U u x) = coordinateWord Y u (φ x) := by
  have c := g.smooth.contDiff
  have v (w : Word ι) : ContDiff ℝ ∞ (coordinateWord U w) :=
    contMDiff_vectorSpace_iff_contDiff.mp (w.eval U).property
  have z (w : Word ι) : ContDiff ℝ ∞ (coordinateWord Y w) :=
    contMDiff_vectorSpace_iff_contDiff.mp (w.eval Y).property
  induction u generalizing x with
  | leaf i =>
    have h := g.push i x
    rw [one_smul,mfderiv_eq_fderiv] at h
    exact h
  | bracket u w i j =>
    have h := related_derivative c (v w) (z w) j x (coordinateWord U u x)
    have k := related_derivative c (v u) (z u) i x (coordinateWord U w x)
    rw [i] at h
    rw [j,(c.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp)
      (coordinateWord U w x) (coordinateWord U u x)] at k
    rw [coordinate_bracket,coordinate_bracket,map_sub,← h,← k,add_sub_add_right_eq_sub]

end Graded

end
end LiYau.VectorForm
