/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Axes

/-! # The deletion kernel for a general pair of unit linear forms -/

public section

namespace Lieb.Deletion

open MeasureTheory Gaussian Matrix
open scoped ComplexConjugate

/-- The quadratic radial expression whose integral controls the pair deletion bound. -/
@[expose] noncomputable def defect (x y : ℂ) :=
  ‖x‖^2 * ‖y‖^2 - 4/5 * (‖x‖^2 + ‖y‖^2) + 3/5

private theorem defect_sum (x y : ℂ) :
    defect (x+y) (x-y) = (‖x‖^2)^2 + (‖y‖^2)^2 - 2*(x^2 * conj (y^2)).re -
      8/5*(‖x‖^2 + ‖y‖^2) + 3/5 := by
  have hab (a b : ℂ) : ‖a-b‖^2 = ‖a‖^2 + ‖b‖^2 - 2*(a*conj b).re := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [defect, h, ← mul_pow, ← norm_mul, ← sq_sub_sq, hab, norm_pow, norm_pow]
  ring

theorem defect_eq {z a b : ℝ} (ha : a ^ 2 = leftWeight z) (hb : b ^ 2 = rightWeight z)
    (w : Plane) :
    defect (w.1 * a + w.2 * b) (w.1 * a - w.2 * b) = kernel z w := by
  have hn (x : ℂ) (r : ℝ) : ‖x * r‖^2 = ‖x‖^2 * r^2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have he : ((w.1 * a)^2 * conj ((w.2 * b)^2)).re =
      (w.1^2 * conj (w.2^2)).re * (a^2*b^2) := by
    rw [mul_pow, mul_pow, map_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [defect_sum, hn, hn, he, ha, hb, kernel, radial]
  ring

variable {ι : Type} [Fintype ι] {a b : ι → ℂ}

theorem pair_axes (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1) :
    ∃ (t : ℝ) (u v : ι → ℂ), 0 ≤ t ∧ t ≤ 1 ∧
      (u ⬝ᵥ star u = 1 ∨ u = 0) ∧ (v ⬝ᵥ star v = 1 ∨ v = 0) ∧ v ⬝ᵥ star u = 0 ∧
      ∀ z w, defect (a ⬝ᵥ plane u v z w) (b ⬝ᵥ plane u v z w) = kernel t w := by
  obtain ⟨c, hc, hc', t, ht, ht', hac⟩ := aligned ha hb
  have hca : c ⬝ᵥ star a = t := by rw [reverse_dot, hac, Complex.conj_ofReal]
  let x := Real.sqrt (leftWeight t)
  let y := Real.sqrt (rightWeight t)
  have hx : x^2 = leftWeight t := Real.sq_sqrt (by unfold leftWeight; linarith)
  have hy : y^2 = rightWeight t := Real.sq_sqrt (by unfold rightWeight; linarith)
  have hx' : (a+c) ⬝ᵥ star (a+c) = ((↑(2*x) : ℂ))^2 := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, ha, hc', hac, hca,
      ← Complex.ofReal_pow, mul_pow, hx, leftWeight]
    push_cast
    ring
  have hy' : (a-c) ⬝ᵥ star (a-c) = ((↑(2*y) : ℂ))^2 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hc', hac, hca,
      ← Complex.ofReal_pow, mul_pow, hy, rightWeight]
    push_cast
    ring
  have hm : (a-c) ⬝ᵥ star (a+c) = 0 := by
    rw [star_add, sub_dotProduct, dotProduct_add, dotProduct_add, ha, hc', hac, hca]
    ring
  refine ⟨t, _, _, ht, ht', axis_unit hx', axis_unit hy', axis_orthogonal hm _ _, ?_⟩
  intro z w
  obtain ⟨hp,hq⟩ := plane_apply hx' hy' hm z w
  rw [add_dotProduct] at hp
  rw [sub_dotProduct] at hq
  push_cast at hp hq
  let Z := plane (axis (a+c) (2*x)) (axis (a-c) (2*y)) z w
  have hf : a ⬝ᵥ Z = w.1 * x + w.2 * y := by
    unfold Z
    linear_combination (hp + hq) / 2
  have hg : c ⬝ᵥ Z = w.1 * x - w.2 * y := by
    unfold Z
    linear_combination (hp - hq) / 2
  change defect (a ⬝ᵥ Z) (b ⬝ᵥ Z) = kernel t w
  rw [hf, ← defect_eq hx hy, ← hg, defect, defect, hc]

theorem pair_nonneg (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1)
    {κ : Type} (s : Finset κ) (V : κ → ι → ℂ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : Integrable (fun z => (∏ i ∈ s, (c + d * ‖V i ⬝ᵥ z‖ ^ 2)) * defect (a ⬝ᵥ z) (b ⬝ᵥ z))
      (stdComplexGaussian ι)) :
    0 ≤ ∫ z, (∏ i ∈ s, (c+d*‖V i ⬝ᵥ z‖^2)) * defect (a ⬝ᵥ z) (b ⬝ᵥ z)
      ∂stdComplexGaussian ι := by
  obtain ⟨t,u,v,ht,ht',hu,hv,hvu,he⟩ := pair_axes ha hb
  apply integral_plane_nonneg hu hv hvu hi
  intro z
  let P := fun i w => V i ⬝ᵥ plane u v z w
  have hP (i : κ) : Regular (P i) := by
    simp only [P, plane, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact Regular.affine _ _ _
  simp_rw [he]
  simpa only [norm_one, one_pow, one_mul, P] using mixture ht ht' s P hP hc hd Regular.one

end Lieb.Deletion
