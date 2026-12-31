/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.SlowMomentum

/-! # Quantitative transfer of the force residual to the current readout -/

@[expose] public section

namespace C19Madelung

open Complex C19SchrodingerPoisson LeanDirac
open Stage1Native.SharedAction
open LeanGauge.Matter (cross)
open scoped ComplexConjugate
noncomputable section

theorem abs_cross_le (x y : ℂ) : |cross x y| ≤ ‖x‖ * ‖y‖ := by
  simpa only [cross, Complex.star_def, norm_mul, norm_conj] using abs_im_le_norm (conj x * y)

theorem directionalRate_add (a : Fin 3) (x dx rx : ℂ) (y dy ry : C19Neighbor → ℂ) :
    directionalRate a x (dx + rx) y (fun d => dy d + ry d) =
      directionalRate a x dx y dy + directionalRate a x rx y ry := by
  simp only [directionalRate, bondRate_add, mul_add, Finset.sum_add_distrib, add_div]

theorem abs_directionalRate_le (a : Fin 3) (x dx : ℂ) (y dy : C19Neighbor → ℂ)
    {mx mdx : ℝ} {my mdy : C19Neighbor → ℝ}
    (hx : ‖x‖ ≤ mx) (hdx : ‖dx‖ ≤ mdx)
    (hy : ∀ d, ‖y d‖ ≤ my d) (hdy : ∀ d, ‖dy d‖ ≤ mdy d) :
    |directionalRate a x dx y dy| ≤
      (∑ d, |c19Weight d * (c19Coord a d : ℝ)| * (mdx * my d + mx * mdy d)) / 12 := by
  unfold directionalRate
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |bondRate x (y d) dx (dy d)| ≤ |cross dx (y d)| + |cross x (dy d)| := abs_add_le _ _
    _ ≤ ‖dx‖ * ‖y d‖ + ‖x‖ * ‖dy d‖ := add_le_add (abs_cross_le _ _) (abs_cross_le _ _)
    _ ≤ _ := add_le_add
      (mul_le_mul hdx (hy d) (norm_nonneg _) ((norm_nonneg _).trans hdx))
      (mul_le_mul hx (hdy d) (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- Replacing the sampled envelope rates by the normalized full native Ψ
force adds only the two endpoint errors. The sitewise bounds are quadratic
in the mesh under a bounded Taylor and native-force tail budget. -/
theorem native_directional_rate_error {ε : ℝ} (hε : ε ≠ 0) (A : Profile CubicSite)
    (V : CubicSite → ℝ) (sA : SpatialSample infiniteC19 ε A) (a : Fin 3) (i : CubicSite) :
    let e := ε ^ 2
    let estimate := fun j => e / 38 * (sA.error + ‖psiTail e (V j) (A j)
      (scaledStencil infiniteC19 e A j) (scaledStencil infiniteC19 e (fun k => V k * A k) j)‖)
    let j := infiniteC19.neighbor i
    let B := fun k => envelopeRate (A k) (sA.lap k) (V k)
    let Bn := normalizedNativeRate e A V
    |directionalRate a (A i) (Bn i) (fun d => A (j d)) (fun d => Bn (j d)) -
      directionalRate a (A i) (B i) (fun d => A (j d)) (fun d => B (j d))| ≤
      (∑ d, |c19Weight d * (c19Coord a d : ℝ)| *
        (estimate i * ‖A (j d)‖ + ‖A i‖ * estimate (j d))) / 12 := by
  intro e estimate j B Bn
  let R := fun k => Bn k - B k
  have hr (k : CubicSite) : ‖R k‖ ≤ estimate k := normalizedNativeRate_sample hε A V sA k
  have h := directionalRate_add a (A i) (B i) (R i) (fun d => A (j d))
    (fun d => B (j d)) (fun d => R (j d))
  have he (k : CubicSite) : B k + R k = Bn k := by dsimp only [R]; abel
  simp only [he] at h
  rw [h, add_sub_cancel_left]
  exact abs_directionalRate_le a _ _ _ _ le_rfl (hr i) (fun _ => le_rfl) (fun d => hr (j d))

end
end C19Madelung
