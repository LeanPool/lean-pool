/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CartesianHardCompressionCore
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Ring

/-! # Eq15 Native Spatial Soft Product -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace C181Broader

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Finite determinant at the literal original soft field on a native
left eigenbasis, using the identical weight as the hard compression at z=0. -/
theorem eq15_soft_spatial_compression_det {I : Type*} [DecidableEq I]
    (G : X →L[ℂ] Y) (u : HilbertBasis I ℂ Y) (l : I → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (l i : ℂ) • u i) (z : ℝ) (J : Finset I) :
    (C182Fredholm.compression (PhysicalKernelDeterminant.eq10SpatialDiscount G z) u J).det =
      ((∏ i ∈ J, (1-(1-z) * l i) : ℝ) : ℂ) := by
  let f (i : I) : ℝ := 1-(1-z) * l i
  have hD (i : I) :
      PhysicalKernelDeterminant.eq10SpatialDiscount G z (u i) = (f i : ℂ) • u i := by
    change u i - (((1-z : ℝ) : ℂ) • G (G.adjoint (u i))) = _
    rw [he i, smul_smul]
    dsimp only [f]
    push_cast
    rw [sub_smul, one_smul]
  have hC : C182Fredholm.compression (PhysicalKernelDeterminant.eq10SpatialDiscount G z) u J =
      Matrix.diagonal (fun i : J => (f i.val : ℂ)) := by
    ext i j
    rw [C182Fredholm.compression, Matrix.of_apply, hD, inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, mul_one, Matrix.diagonal_apply_eq]
    · have hne : i.val ≠ j.val := fun hh => h (Subtype.ext hh)
      rw [ite_eq_right hne, mul_zero, Matrix.diagonal_apply_ne _ h]
  rw [hC, Matrix.det_diagonal]
  exact (Finset.prod_coe_sort J (fun i : I => (f i : ℂ))).trans (map_prod Complex.ofRealHom f
    J).symm

/-- On the exact native left profile basis, the positive canonical soft
action and its product have the same factors for every field z∈[0,1].
This takes the genuine archived spatial window-action witness, not a
supplied PGF or assumed alignment of different eigenvalue lists. -/
theorem eq15_native_soft_product_of_action {I : Type}
    (G : X →L[ℂ] Y) (u : HilbertBasis I ℂ Y) (l : I → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (l i : ℂ) • u i)
    {z Z δ : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hZ : 0 < Z)
    (hδ : 0 < δ) (hn : ∀ i, 0 ≤ l i) (hf : ∀ i, δ ≤ 1 - l i) (ht : Summable l)
    (hAction : IsPhysicalWindowAction G z (-Real.log Z)) :
    Summable (fun i => Real.log (1-(1-z) * l i)) ∧
      -Real.log Z = ∑' i, -Real.log (1-(1-z) * l i) ∧
      HasProd (fun i => (1-l i) + z * l i) Z := by
  classical
  let f (i : I) := 1-(1-z) * l i
  have hδf (i : I) : δ ≤ f i :=
    (hf i).trans (sub_le_sub_left (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hz) (hn i)) 1)
  have hf' (i : I) : 0 < f i := hδ.trans_le (hδf i)
  have hl : Summable (fun i => Real.log (f i)) := by
    apply ((ht.mul_left (1-z)).div_const δ).of_norm_bounded
    intro i
    exact C182Fredholm.singleton_log_bound hδ (mul_nonneg (sub_nonneg.mpr hz₁) (hn i)) (hδf i)
  have hT : Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
      (PhysicalKernelDeterminant.eq10SpatialDiscount G z) u s).det.re))
      atTop (𝓝 (∑' i, -Real.log (f i))) := by
    refine hl.neg.hasSum.congr' (Eventually.of_forall fun s => ?_)
    change (∑ i ∈ s, -Real.log (f i)) = -Real.log ((C182Fredholm.compression
      (PhysicalKernelDeterminant.eq10SpatialDiscount G z) u s).det.re)
    rw [eq15_soft_spatial_compression_det G u l he z s, Complex.ofReal_re,
      Real.log_prod (fun i _ => (hf' i).ne'), Finset.sum_neg_distrib]
  have hEq := tendsto_nhds_unique (hAction I u) hT
  have hLog : Real.log Z = ∑' i, Real.log (f i) := by
    rw [tsum_neg] at hEq
    exact neg_injective hEq
  have hExp := Real.hasProd_of_hasSum_log hf' hl.hasSum
  rw [← hLog, Real.exp_log hZ] at hExp
  exact ⟨hl, hEq, hExp.congr (fun i ↦ by dsimp [f]; ring_nf)⟩

end C181Broader
