/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Moment
public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Basis.Degrees2
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.PairingTime
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Polynomial moment uniqueness and normalized dual columns at each observation level. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Dual column with the center factor restored and the site conjugation removed. -/
noncomputable def bfpsDualColumn {N : ℕ} (t : ℝ) (y : Config N) (n : Fin N) (z : ℤ)
    (j : Fin N) : ℝ :=
  if hj : j ≤ n then (2 : ℝ) ^ (y.val j - z) * phiMode t y n j hj z else 0

open Classical in
theorem bfps_dual_column_is_polynomial {N : ℕ} (t : ℝ) (y : Config N) (n j : Fin N) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n.val ∧ ∀ z : ℤ,
      bfpsDualColumn t y n z j = p.eval (z : ℝ) := by
  by_cases hj : j ≤ n
  · obtain ⟨p, hp, he⟩ := (phi_biorthogonal t y n j j hj hj).1
    refine ⟨C ((2 : ℝ) ^ y.val j) * p, (natDegree_C_mul_le _ _).trans (hp.trans (Nat.sub_le ..)),
      fun z => ?_⟩
    rw [bfpsDualColumn, dite_eq_left hj, he, ← mul_assoc, ← zpow_add₀ two_ne_zero,
      sub_add_cancel, eval_mul, eval_C]
  · exact ⟨0, by simp, fun z => by rw [bfpsDualColumn, dite_eq_right hj, eval_zero]⟩

open Classical in
theorem hasSum_bfps_dual_column_pairing {N : ℕ} (t : ℝ) (y : Config N)
    (n j k : Fin N) (hk : k ≤ n) :
    HasSum (fun z : ℤ => bfpsDualColumn t y n z j *
        bfpsWeightedPsi t ((n.val : ℤ) - k.val) (y.val k) z)
      (if k = j then 1 else 0) := by
  by_cases hj : j ≤ n
  · have hs := ((phi_biorthogonal t y n j k hj hk).2.1).mul_left ((2 : ℝ) ^ (y.val j - y.val k))
    have h := hs.congr_fun (g := fun z : ℤ => bfpsDualColumn t y n z j *
      bfpsWeightedPsi t ((n.val : ℤ) - k.val) (y.val k) z) (fun z => by
        rw [bfpsDualColumn, dite_eq_left hj, bfpsWeightedPsi, mul_right_comm
          ((2 : ℝ) ^ (y.val j - z)), ← mul_assoc, ← zpow_add₀ two_ne_zero,
          sub_add_sub_cancel, mul_assoc])
    by_cases hkj : k = j
    · subst k
      simpa only [sub_self, zpow_zero, one_mul] using h
    · simpa only [ite_eq_right hkj, mul_zero] using h
  · have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp only [bfpsDualColumn, dite_eq_right hj, zero_mul, ite_eq_right hkj]
    simp

open Classical in
private theorem bfps_level_moment_det_ne_zero {N : ℕ} (t : ℝ≥0) (y : Config N)
    (n : Fin N) :
    ((bfpsMomentLimit t y).submatrix (fun i : Finset.Iic n => i.val)
      (fun i : Finset.Iic n => i.val)).det ≠ 0 := by
  have htri : ((bfpsMomentLimit t y).submatrix (fun i : Finset.Iic n => i.val)
      (fun i : Finset.Iic n => i.val)).IsUpperTriangular := fun _ _ h =>
    bfps_moment_limit_below_diagonal t y h
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.submatrix_apply, bfps_moment_limit_diag, Finset.prod_const_one]
  exact one_ne_zero

open Classical in
/-- The available moments distinguish polynomials at the observation level. -/
theorem bfps_polynomial_eq_zero_of_moments {N : ℕ} (t : ℝ≥0) (y : Config N) (n : Fin N)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ n.val)
    (h : ∀ j : Fin N, j ≤ n → HasSum (fun z : ℤ =>
      p.eval (z : ℝ) * bfpsWeightedPsi t ((n.val : ℤ) - j.val) (y.val j) z) 0) :
    ∀ z : ℤ, p.eval (z : ℝ) = 0 := by
  obtain ⟨c, hc⟩ := virtual_basis_eval_span n p hp
  let M := (bfpsMomentLimit t y).submatrix (fun i : Finset.Iic n => i.val)
    (fun i : Finset.Iic n => i.val)
  let c' : Finset.Iic n → ℝ := fun i => c i.val
  have hEval (z : ℤ) : p.eval (z : ℝ) =
      ∑ i : Finset.Iic n, c' i * virtualPolynomial i.val n z := by
    change p.eval (z : ℝ) = ∑ i : Finset.Iic n, c i.val * virtualPolynomial i.val n z
    rw [← Finset.sum_subtype (Finset.Iic n) (fun _ => Iff.rfl)
      (fun i => c i * virtualPolynomial i n z), hc]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    have hni : n < i := lt_of_not_ge (fun he => hi (Finset.mem_Iic.mpr he))
    rw [virtual_polynomial_before_birth hni, mul_zero]
  have hzero : M.vecMul c' = M.vecMul 0 := by
    rw [Matrix.zero_vecMul]
    funext j
    change (∑ i : Finset.Iic n, c' i * bfpsMomentLimit t y i.val j.val) = 0
    have hj := Finset.mem_Iic.mp j.property
    have hs := hasSum_sum (s := Finset.univ) (fun (i : Finset.Iic n) _ =>
      (hasSum_virtual_basis_moment t y i.val n j.val hj).mul_left (c' i))
    have hu := hs.congr_fun
      (g := fun z : ℤ => p.eval (z : ℝ) * bfpsWeightedPsi t ((n.val : ℤ) - j.val) (y.val j.val) z)
      (fun z => by simp only [hEval z, Finset.sum_mul, mul_assoc])
    exact hu.unique (h j.val hj)
  have hc' : c' = 0 :=
    (Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A := M)).mpr (isUnit_iff_ne_zero.mpr
        (bfps_level_moment_det_ne_zero t y n)))) hzero
  intro z
  simp only [hEval z, hc', Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end KPZDirectedLandscape.TASEP
