/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Degrees
public import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Moment
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.NewtonConvolution
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Moments
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients2
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Propagation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Summation by parts lowers both the observation level and the positive mode,
giving the same virtual-row moment at each level at which the mode is present. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The terminal mode with the geometric weight removed and the center normalized. -/
noncomputable def bfpsWeightedPsi (t : ℝ) (k a z : ℤ) : ℝ :=
  (2 : ℝ) ^ (z - a) * psiMode t k a z

open Classical in
private theorem bfps_weighted_psi_zero (t : ℝ≥0) (a z : ℤ) :
    bfpsWeightedPsi t 0 a z = poissonCoeff t (z - a) := by
  rw [bfpsWeightedPsi, ← Int.natCast_zero, psiMode_nat_eq_schutzF, pow_zero, one_mul,
    schutzF_neg_nat]
  simp

open Classical in
private theorem bfps_weighted_psi_succ (t : ℝ) (k a z : ℤ) :
    bfpsWeightedPsi t (k + 1) a z = bfpsWeightedPsi t k a (z + 1) -
      bfpsWeightedPsi t k a z := by
  simp only [bfpsWeightedPsi, psiMode_succ, mul_sub, ← mul_assoc]
  congr 1
  rw [show z + 1 - a = (z - a) + 1 by omega, zpow_add₀ two_ne_zero, zpow_one]

open Classical in
private theorem bfps_hasSum_weighted_psi_step (t : ℝ) (k a : ℤ) (f : ℤ → ℝ)
    (hf : Summable (fun z => f z * bfpsWeightedPsi t k a z)) {B : ℝ}
    (hd : HasSum (fun z => (f (z - 1) - f z) * bfpsWeightedPsi t k a z) B) :
    HasSum (fun z => f z * bfpsWeightedPsi t (k + 1) a z) B := by
  have hs := (hd.add hf.hasSum).congr_fun (g := fun z : ℤ =>
    f (z - 1) * bfpsWeightedPsi t k a z) (fun z => by ring)
  have ht := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hs).congr_fun
    (g := fun z : ℤ => f z * bfpsWeightedPsi t k a (z + 1)) (fun z => by
      change f z * bfpsWeightedPsi t k a (z + 1) =
        f (z + 1 - 1) * bfpsWeightedPsi t k a (z + 1)
      rw [add_sub_cancel_right])
  have hu := ht.sub hf.hasSum
  rw [add_sub_cancel_right] at hu
  exact hu.congr_fun fun z => by rw [bfps_weighted_psi_succ, mul_sub]

open Classical in
private theorem bfps_summable_polynomial_weighted_psi (t : ℝ≥0) (a : ℤ)
    (k : ℕ) (p : Polynomial ℝ) :
    Summable (fun z : ℤ => p.eval (z : ℝ) * bfpsWeightedPsi t (k : ℤ) a z) := by
  induction k generalizing p with
  | zero =>
    have hs := (hasSum_newtonPoisson p _ le_rfl t a).1
    have hz : HasSum (fun z : ℤ => p.eval (z : ℝ) * bfpsWeightedPsi t 0 a z)
        (newtonPoisson p.natDegree t (fun z : ℤ => p.eval (z : ℝ)) a) := by
      refine phi_hasSum_of_nat_offset a (fun z hz => ?_) (hs.congr_fun fun m => ?_)
      · rw [bfps_weighted_psi_zero, poissonCoeff, ite_eq_right (by omega), mul_zero]
      · rw [bfps_weighted_psi_zero, add_sub_cancel_left, Int.cast_add, Int.cast_natCast, mul_comm]
    exact hz.summable
  | succ k ih =>
    let q := p.comp (X - C 1) - p
    have hq := (ih q).hasSum.congr_fun
      (g := fun z : ℤ => (p.eval ((z - 1 : ℤ) : ℝ) - p.eval (z : ℝ)) *
        bfpsWeightedPsi t (k : ℤ) a z)
      (fun z => by
        simp only [q, eval_sub, eval_comp, eval_X, eval_C, Int.cast_sub, Int.cast_one])
    exact mod_cast (bfps_hasSum_weighted_psi_step t (k : ℤ) a
      (fun z : ℤ => p.eval (z : ℝ)) (ih p) hq).summable

open Classical in
private theorem bfps_summable_virtual_weighted_psi {N : ℕ} (t : ℝ≥0) (a : ℤ) (k : ℕ)
    (i n : Fin N) :
    Summable (fun z : ℤ => virtualPolynomial i n z * bfpsWeightedPsi t (k : ℤ) a z) := by
  by_cases hi : i ≤ n
  · simp_rw [virtual_polynomial_eq_rising_eval i n hi]
    exact bfps_summable_polynomial_weighted_psi t a k _
  · simp only [virtual_polynomial_before_birth (lt_of_not_ge hi), zero_mul, summable_zero]

open Classical in
private theorem bfps_virtual_moment_at_birth {N : ℕ} (t : ℝ≥0) (y : Config N)
    (i j : Fin N) (k : ℕ) (n : Fin N) (hn : n.val = j.val + k) :
    HasSum (fun z : ℤ => virtualPolynomial i n z * bfpsWeightedPsi t (k : ℤ) (y.val j) z)
      (∑' z : ℤ, virtualPolynomial i j z * bfpsWeightedPsi t 0 (y.val j) z) := by
  induction k generalizing n with
  | zero =>
    have he : n = j := Fin.ext (by omega)
    subst n
    exact (bfps_summable_virtual_weighted_psi t (y.val j) 0 i j).hasSum
  | succ k ih =>
    let m : Fin N := ⟨j.val + k, by have := n.isLt; omega⟩
    have hmn : m.val + 1 = n.val := by dsimp [m]; omega
    rw [Nat.cast_succ]
    apply bfps_hasSum_weighted_psi_step t (k : ℤ) (y.val j) _
      (bfps_summable_virtual_weighted_psi t (y.val j) k i n)
    exact (ih m rfl).congr_fun fun z => by rw [virtual_basis_backward_step i m n hmn]

open Classical in
/-- Every mixed-level moment of an available mode agrees with the top-level pairing. -/
theorem hasSum_virtual_basis_moment {N : ℕ} (t : ℝ≥0) (y : Config N)
    (i n j : Fin N) (hj : j ≤ n) :
    HasSum (fun z : ℤ => virtualPolynomial i n z *
        bfpsWeightedPsi t ((n.val : ℤ) - j.val) (y.val j) z)
      (bfpsMomentLimit t y i j) := by
  let top : Fin N := ⟨N - 1, by have := i.isLt; omega⟩
  have hjv : j.val ≤ n.val := hj
  have hjt : j.val ≤ top.val := by dsimp [top]; have := j.isLt; omega
  have htop := bfps_virtual_moment_at_birth t y i j (top.val - j.val) top (by omega)
  rw [Nat.cast_sub hjt] at htop
  have ht : (fun z : ℤ => virtualPolynomial i top z *
      bfpsWeightedPsi t ((top.val : ℤ) - j.val) (y.val j) z) =
      fun z : ℤ => virtualPolynomial i top z * bfpsTerminal t y z j := by
    funext z
    rw [bfpsTerminal_eq_weighted_psiMode]
    rfl
  rw [ht] at htop
  have he := htop.tsum_eq
  change bfpsMomentLimit t y i j = _ at he
  have hs := bfps_virtual_moment_at_birth t y i j (n.val - j.val) n (by omega)
  rw [Nat.cast_sub hjv, ← he] at hs
  exact hs

open Classical in
private theorem bfps_weighted_psi_zero_hasSum (t : ℝ≥0) (a : ℤ) :
    HasSum (fun z : ℤ => bfpsWeightedPsi t 0 a z) 1 := by
  have hs := (hasSum_newtonPoisson (1 : Polynomial ℝ) 0 (by simp) t a).1
  have ht : HasSum (fun m : ℕ => poissonCoeff t m) 1 := by
    simpa [newtonPoisson] using hs
  refine phi_hasSum_of_nat_offset a (fun z hz => ?_) (ht.congr_fun fun m => ?_)
  · rw [bfps_weighted_psi_zero, poissonCoeff, ite_eq_right (by omega)]
  · rw [bfps_weighted_psi_zero, add_sub_cancel_left]

open Classical in
theorem bfps_moment_limit_below_diagonal {N : ℕ} (t : ℝ≥0) (y : Config N)
    {i j : Fin N} (h : j < i) : bfpsMomentLimit t y i j = 0 := by
  have hs := hasSum_virtual_basis_moment t y i j j le_rfl
  simp only [virtual_polynomial_before_birth h, zero_mul] at hs
  exact hs.unique (by simp)

open Classical in
theorem bfps_moment_limit_diag {N : ℕ} (t : ℝ≥0) (y : Config N) (i : Fin N) :
    bfpsMomentLimit t y i i = 1 := by
  have hs := hasSum_virtual_basis_moment t y i i i le_rfl
  simp only [virtual_polynomial_self, sub_self, one_mul] at hs
  exact hs.unique (bfps_weighted_psi_zero_hasSum t (y.val i))

open Classical in
theorem bfpsMomentLimit_det_ne_zero {N : ℕ} (t : ℝ≥0) (y : Config N) :
    (bfpsMomentLimit t y).det ≠ 0 := by
  have htri : (bfpsMomentLimit t y).IsUpperTriangular := fun _ _ h =>
    bfps_moment_limit_below_diagonal t y h
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [bfps_moment_limit_diag, Finset.prod_const_one]
  exact one_ne_zero

end KPZDirectedLandscape.TASEP
