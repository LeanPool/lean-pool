/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedNatural
public import LeanPool.LiYau.Varying.StepTwo

/-! # Naturality of all bracket lengths under a scaled projection -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {Y : ι → VectorForm.Field 𝓘(ℝ, F) F}
theorem scale_word {a : ℝ} (g : ScaledMap U Y φ a) (u : Word ι) (x : E) :
    fderiv ℝ φ x (coordinateWord U u x) = a^u.length • coordinateWord Y u (φ x) := by
  have c := g.smooth.contDiff
  have v (w : Word ι) : ContDiff ℝ ∞ (coordinateWord U w) :=
    contMDiff_vectorSpace_iff_contDiff.mp (w.eval U).property
  have z (w : Word ι) : ContDiff ℝ ∞ (coordinateWord Y w) :=
    contMDiff_vectorSpace_iff_contDiff.mp (w.eval Y).property
  induction u generalizing x with
  | leaf i =>
    have h := g.push i x
    rw [mfderiv_eq_fderiv] at h
    rw [Word.length,pow_one]
    exact h
  | bracket u w i j =>
    have h := Graded.related_derivative c (v w) (contDiff_const.smul (z w)) j x
      (coordinateWord U u x)
    have k := Graded.related_derivative c (v u) (contDiff_const.smul (z u)) i x
      (coordinateWord U w x)
    rw [i] at h
    rw [j,(c.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp)
      (coordinateWord U w x) (coordinateWord U u x)] at k
    rw [coordinate_bracket,map_sub,← add_sub_add_right_eq_sub
      (fderiv ℝ φ x (fderiv ℝ (coordinateWord U w) x (coordinateWord U u x)))
      (fderiv ℝ φ x (fderiv ℝ (coordinateWord U u) x (coordinateWord U w x)))
      (fderiv ℝ (fderiv ℝ φ) x (coordinateWord U u x) (coordinateWord U w x)),h,k]
    rw [coordinate_bracket,Word.length,pow_add,smul_sub]
    change fderiv ℝ (a^w.length • coordinateWord Y w) (φ x) _ -
      fderiv ℝ (a^u.length • coordinateWord Y u) (φ x) _ = _
    rw [(((z w).differentiable (by simp) _).hasFDerivAt.const_smul _).fderiv,
      (((z u).differentiable (by simp) _).hasFDerivAt.const_smul _).fderiv]
    have t (r : ℝ) (L₀ : F →L[ℝ] F) (z : F) : (r • L₀) z = r • L₀ z := rfl
    simp only [t,map_smul,smul_smul,mul_comm]


end
end LiYau.Varying
