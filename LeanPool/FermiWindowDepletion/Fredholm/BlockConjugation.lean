/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.Fredholm.HilbertCompression
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact block-congruence determinants on finite eigenbasis sections of the
normalizing factor, without assuming these sections invariant for the normalized B.
Also an explicit positive singleton product from trace and a fixed-radius strip floor. -/

@[expose] public section


noncomputable section
open Filter Finset ContinuousLinearMap
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace C182Fredholm
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [DecidableEq I]

theorem compression_congruence_det (A B : E →L[ℂ] E) (u : I → E) (d : I → ℝ)
    (he : ∀ i, A (u i) = (d i : ℂ) • u i) (s : Finset I) :
    (compression (A.adjoint ∘L B ∘L A) u s).det =
      ((∏ i ∈ s, (d i)^2 : ℝ) : ℂ) * (compression B u s).det := by
  let w (i : s) : ℂ := (d i.val : ℂ)
  have hm : compression (A.adjoint ∘L B ∘L A) u s =
      Matrix.diagonal w * compression B u s * Matrix.diagonal w := by
    ext i j
    simp only [compression, Matrix.of_apply, comp_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [adjoint_inner_right, he, he, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    dsimp [w]
    ring
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  push_cast
  simp only [w, prod_pow, prod_coe_sort s (fun i => (d i : ℂ))]
  ring

theorem singleton_log_bound {z k : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (hf : k ≤ 1 - z) :
    ‖Real.log (1-z)‖ ≤ z / k := by
  have hp := hk.trans_le hf
  have hlog : Real.log (1-z) ≤ 0 := Real.log_nonpos hp.le (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonpos hlog]
  have h := Real.one_sub_inv_le_log_of_pos hp
  calc
    _ ≤ (1 - z)⁻¹ - 1 := by linarith
    _ = z / (1 - z) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left hz hk hf

/-- Each eigenvalue defect has a strict positive deficiency and finite total trace.
No probability or determinant lower bound is supplied. -/
theorem singleton_product_positive {J : Type*} (zs : J → ℝ) {k : ℝ} (hk : 0 < k)
    (hz : ∀ j, 0 ≤ zs j) (hf : ∀ j, k ≤ 1 - zs j) (htrace : Summable zs) :
    HasProd (fun j => 1 - zs j) (Real.exp (∑' j, Real.log (1 - zs j))) ∧
    0 < ∏' j, (1 - zs j) := by
  have hsum : Summable (fun j => Real.log (1-zs j)) :=
    (htrace.div_const k).of_norm_bounded (fun j => singleton_log_bound hk (hz j) (hf j))
  have hp : HasProd (fun j => 1 - zs j) (Real.exp (∑' j, Real.log (1-zs j))) := by
    simpa only [Function.comp_def, Real.exp_log (hk.trans_le (hf _))] using hsum.hasSum.rexp
  exact ⟨hp, hp.tprod_eq.symm ▸ Real.exp_pos _⟩

end C182Fredholm
