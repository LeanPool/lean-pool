/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Eq14 Cartesian Hard Compression Core -/

public section
noncomputable section

open Filter ContinuousLinearMap
open scoped BigOperators Topology InnerProductSpace

namespace C181Broader

/-- The true product-index occupation list is summable, and a strict defect
floor of the first factor remains a floor for every product occupation.
No distinct-value reduction is made. -/
theorem eq14_cartesian_occupation_gap {I J : Type*}
    (ell : I → ℝ) (eta : J → ℝ) {δ : ℝ}
    (hell : ∀ i, 0 ≤ ell i) (heta : ∀ j, 0 ≤ eta j)
    (hηmax : ∀ j, eta j ≤ 1) (hgap : ∀ i, δ ≤ 1 - ell i)
    (hls : Summable ell) (hes : Summable eta) :
    Summable (fun p : I × J => ell p.1 * eta p.2) ∧
    (∀ p : I × J, 0 ≤ ell p.1 * eta p.2) ∧
    ∀ p : I × J, δ ≤ 1 - ell p.1 * eta p.2 := by
  have hnn (p : I × J) : 0 ≤ ell p.1 * eta p.2 :=
    mul_nonneg (hell p.1) (heta p.2)
  have hfiber (i : I) :
      (∑' j, ell i * eta j) = ell i * ∑' j, eta j :=
    hes.tsum_mul_left (ell i)
  refine ⟨(summable_prod_of_nonneg hnn).2
    ⟨fun i => hes.mul_left (ell i), (hls.mul_right (∑' j, eta j)).congr
      (fun i => (hfiber i).symm)⟩, hnn, fun p => ?_⟩
  have hle : ell p.1 * eta p.2 ≤ ell p.1 :=
    (mul_le_mul_of_nonneg_left (hηmax p.2) (hell p.1)).trans_eq (mul_one _)
  exact (hgap p.1).trans (sub_le_sub_left hle 1)

variable {E Y I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Each finite hard compression of the actual aperture operator, taken in
its left Gram eigenbasis, is exactly the product of the retained defects. -/
theorem eq14_hard_spatial_compression_det [DecidableEq I]
    (G : E →L[ℂ] Y) (d : HilbertBasis I ℂ Y) (m : I → ℝ)
    (he : ∀ i, G (G.adjoint (d i)) = (m i : ℂ) • d i) (s : Finset I) :
    (C182Fredholm.compression (PhysicalKernelDeterminant.eq10SpatialDiscount G 0) d s).det =
      ((∏ i ∈ s, (1 - m i) : ℝ) : ℂ) := by
  let f (i : I) : ℝ := 1 - m i
  have hD (i : I) :
      PhysicalKernelDeterminant.eq10SpatialDiscount G 0 (d i) = (f i : ℂ) • d i := by
    change d i - ((1 - (0 : ℝ) : ℝ) : ℂ) • G (G.adjoint (d i)) = _
    rw [he i, sub_zero, Complex.ofReal_one, one_smul]
    dsimp only [f]
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hC :
      C182Fredholm.compression (PhysicalKernelDeterminant.eq10SpatialDiscount G 0) d s =
        Matrix.diagonal (fun i : s => (f i.val : ℂ)) := by
    ext i j
    rw [C182Fredholm.compression, Matrix.of_apply, hD, inner_smul_right,
      orthonormal_iff_ite.mp d.orthonormal]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, mul_one, Matrix.diagonal_apply_eq]
    · have hne : i.val ≠ j.val := fun hh => h (Subtype.ext hh)
      rw [ite_eq_right hne, mul_zero, Matrix.diagonal_apply_ne _ h]
  rw [hC, Matrix.det_diagonal]
  exact (Finset.prod_coe_sort s (fun i : I => (f i : ℂ))).trans
    (map_prod Complex.ofRealHom f s).symm

/-- The original hard action's determinant functional converges along this
same left eigenbasis. Neither a stochastic law nor a radius limit is used. -/
theorem eq14_hard_spatial_compression_limit [DecidableEq I]
    (G : E →L[ℂ] Y) (d : HilbertBasis I ℂ Y) (m : I → ℝ)
    (he : ∀ i, G (G.adjoint (d i)) = (m i : ℂ) • d i)
    {δ : ℝ} (hδ : 0 < δ) (hn : ∀ i, 0 ≤ m i)
    (hf : ∀ i, δ ≤ 1 - m i) (ht : Summable m) :
    Tendsto (fun s : Finset I =>
      -Real.log ((C182Fredholm.compression
        (PhysicalKernelDeterminant.eq10SpatialDiscount G 0) d s).det.re))
      atTop (𝓝 (∑' i, -Real.log (1 - m i))) := by
  have hlog : Summable (fun i => Real.log (1 - m i)) :=
    (ht.div_const δ).of_norm_bounded (fun i => C182Fredholm.singleton_log_bound hδ (hn i) (hf i))
  have htend : Tendsto (fun s : Finset I => ∑ i ∈ s, -Real.log (1 - m i))
      atTop (𝓝 (∑' i, -Real.log (1 - m i))) := hlog.neg.hasSum
  refine htend.congr' (Eventually.of_forall fun s => ?_)
  change (∑ i ∈ s, -Real.log (1 - m i)) =
    -Real.log ((C182Fredholm.compression (PhysicalKernelDeterminant.eq10SpatialDiscount G 0) d
      s).det.re)
  rw [eq14_hard_spatial_compression_det G d m he s, Complex.ofReal_re,
    Real.log_prod (fun i _ => (hδ.trans_le (hf i)).ne'), Finset.sum_neg_distrib]

end C181Broader
