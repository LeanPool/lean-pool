/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Moment2
public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Layer.Kernel
import LeanPool.KPZDirectedLandscape.TASEP.Basis.ChangeBasis2
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Propagation2
import Mathlib.Probability.ConditionalProbability

/-! The finite signed kernel and its biorthogonal limit share the same site conjugation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The geometric-gauge TASEP kernel with the available dual modes at the column level. -/
noncomputable def biorthogonalKernel {N : ℕ} (t : ℝ) (y : Config N)
    (a b : Fin N × ℤ) : ℝ :=
  -(if a.1 < b.1 then qPower (b.1.val - a.1.val) a.2 b.2 else 0) +
    ∑ j : Finset.Iic b.1,
      psiMode t ((a.1.val : ℤ) - j.val.val) (y.val j.val) a.2 *
        phiMode t y b.1 j.val (Finset.mem_Iic.mp j.property) b.2

open Classical in
/-- Evaluate the signed kernel at fixed integer sites using a normalized moment inverse. -/
noncomputable def bfpsKernelWithInverse {N : ℕ} (t : ℝ) (y : Config N)
    (a b : Fin N × ℤ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  -((2 : ℝ) ^ (a.2 - b.2) * (if a.1 < b.1 then qPower (b.1.val - a.1.val) a.2 b.2 else 0)) +
    ∑ j : Fin N, bfpsWeightedPsi t ((a.1.val : ℤ) - j.val) (y.val j) a.2 *
      (A *ᵥ (fun i => virtualPolynomial i b.1 b.2)) j

open Classical in
theorem bfps_signed_layer_eq_rebased_entry {N : ℕ} (t : ℝ≥0) (y : Config N) {L U : ℤ}
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) (p q : RectanglePoint N L U)
    (hD : (1 - rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ).det ≠ 0)
    (hM : ((rectangleB * (1 - rectangleW)⁻¹) *
        (rectangleC (bfpsTerminal t y) : Matrix (RectanglePoint N L U) (Fin N) ℝ)).det ≠ 0) :
    signedLayerKernel rectangleB (rectangleC (bfpsTerminal t y)) (1 - rectangleW) hD hM p q =
      bfpsKernelWithInverse t y (p.1, p.2.val) (q.1, q.2.val)
        (rebasedMoment L U (bfpsTerminal t y))⁻¹ := by
  let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
  let R : Matrix (RectanglePoint N L U) (Fin N) ℝ := D⁻¹ * rectangleC (bfpsTerminal t y)
  let M : Matrix (Fin N) (Fin N) ℝ := (rectangleB * D⁻¹) * rectangleC (bfpsTerminal t y)
  let V : Matrix (Fin N) (RectanglePoint N L U) ℝ :=
    Matrix.of fun i s => virtualPolynomial i s.1 s.2.val
  change (((1 - D⁻¹) + R * M⁻¹ * rectangleB * D⁻¹) :
    Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ) p q = _
  rw [Matrix.mul_assoc (R * M⁻¹), Matrix.mul_assoc R]
  have hc : M⁻¹ * (rectangleB * D⁻¹) = (rebasedMoment L U (bfpsTerminal t y))⁻¹ * V :=
    bfps_rebased_rectangle_column L U _
  rw [hc, Matrix.add_apply, bfps_rectangle_ordered_part p q, bfpsKernelWithInverse]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : R p j = bfpsWeightedPsi t ((p.1.val : ℤ) - j.val) (y.val j) p.2.val :=
    rectangle_propagated_terminal t y hL p j
  rw [hr]
  rfl

open Classical in
theorem bfps_kernel_at_inverse_limit {N : ℕ} (t : ℝ≥0) (y : Config N) (a b : Fin N × ℤ) :
    bfpsKernelWithInverse t y a b (bfpsMomentLimit t y)⁻¹ =
      (2 : ℝ) ^ (a.2 - b.2) * biorthogonalKernel t y a b := by
  rw [bfpsKernelWithInverse, bfps_inverse_moment_mul_virtual, biorthogonalKernel, mul_add,
    mul_neg, Finset.mul_sum]
  congr 1
  have he : (∑ j : Fin N, bfpsWeightedPsi t ((a.1.val : ℤ) - j.val) (y.val j) a.2 *
        bfpsDualColumn t y b.1 b.2 j) =
      ∑ j ∈ Finset.Iic b.1, bfpsWeightedPsi t ((a.1.val : ℤ) - j.val) (y.val j) a.2 *
        bfpsDualColumn t y b.1 b.2 j := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    rw [bfpsDualColumn, dite_eq_right (fun h => hj (Finset.mem_Iic.mpr h)), mul_zero]
  rw [he, Finset.sum_subtype (Finset.Iic b.1) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bfpsDualColumn, dite_eq_left (Finset.mem_Iic.mp j.property), bfpsWeightedPsi,
    mul_mul_mul_comm, ← zpow_add₀ two_ne_zero, sub_add_sub_cancel]

end KPZDirectedLandscape.TASEP
