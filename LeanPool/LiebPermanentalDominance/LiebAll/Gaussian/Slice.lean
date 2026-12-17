/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Rotate
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Splitting off one standard complex Gaussian -/

public section
namespace Lieb.Gaussian
open Matrix MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℂ}

/-- The matrix that keeps the orthogonal component and supplies a new independent coordinate. -/
@[expose] noncomputable def replace (w : ι → ℂ) : Matrix ι (ι ⊕ Unit) ℂ :=
  fromCols (1 - vecMulVec (star w) w) (of fun i _ => star (w i))

/-- Subtracts the component of z in the distinguished complex direction. -/
@[expose] noncomputable def perp (w z : ι → ℂ) : ι → ℂ :=
  z - (w ⬝ᵥ z) • star w

omit [DecidableEq ι] in
theorem perp_dot (hw : w ⬝ᵥ star w = 1) (z : ι → ℂ) :
    w ⬝ᵥ perp w z = 0 := by
  simp [perp, dotProduct_sub, dotProduct_smul, hw]

theorem replace_gram (hw : w ⬝ᵥ star w = 1) :
    replace w * (replace w)ᴴ = 1 := by
  let W : Matrix ι Unit ℂ := of fun i _ => star (w i)
  have h : W * Wᴴ = vecMulVec (star w) w := by
    ext i j
    simp [W, Matrix.mul_apply, vecMulVec]
  rw [replace, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
    h, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star,
    sub_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec, hw, one_smul]
  abel

theorem replace_apply (w z : ι → ℂ) (ξ : Unit → ℂ) :
    replace w *ᵥ Sum.elim z ξ = perp w z + ξ () • star w := by
  rw [replace, fromCols_mulVec_sumElim, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  ext i
  simp [perp, mulVec, dotProduct, mul_comm]

omit [DecidableEq ι] in
theorem integral_slice {F : (ι → ℂ) → ℝ} (hw : w ⬝ᵥ star w = 1)
    (hf : Measurable F) (hi : Integrable F (stdComplexGaussian ι)) :
    (∫ z, F z ∂stdComplexGaussian ι) =
      ∫ z, ∫ ξ, F (perp w z + ξ • star w) ∂stdComplexGaussianOne ∂stdComplexGaussian ι := by
  classical
  have hm : MeasurePreserving (replace w).mulVec (stdComplexGaussian (ι ⊕ Unit))
      (stdComplexGaussian ι) := ⟨measurable_mul _, gaussian_map (replace_gram hw)⟩
  have hix := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  conv_lhs => rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ z, (F ∘ (replace w).mulVec) z ∂stdComplexGaussian (ι ⊕ Unit)) = _
  rw [(integrable_and_integral_stdComplexGaussian_sum hix).2]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Function.comp_apply, replace_apply]
  have he : MeasurePreserving (Function.eval ()) (stdComplexGaussian Unit) stdComplexGaussianOne :=
    measurePreserving_eval _ _
  have hF : Measurable (fun ξ : ℂ => F (perp w z + ξ • star w)) := by fun_prop
  conv_rhs => rw [← he.map_eq, integral_map he.measurable.aemeasurable hF.aestronglyMeasurable]

end Lieb.Gaussian
