/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients2
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Moments
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! The full Poisson moment of the shifted binomial polynomial in Schütz (2.8). -/

public section

open Polynomial
open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private noncomputable def shiftedSchutzChoose (k : ℕ) (c : ℤ) : Polynomial ℝ :=
  C ((k.factorial : ℝ)⁻¹) * ∏ i ∈ Finset.range k, (X - C ((i : ℝ) - (c : ℝ)))

private theorem shiftedSchutzChoose_natDegree_le (k : ℕ) (c : ℤ) :
    (shiftedSchutzChoose k c).natDegree ≤ k := by
  unfold shiftedSchutzChoose
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (1 : ℕ) :=
      Finset.sum_le_sum (fun i _ => natDegree_X_sub_C_le ((i : ℝ) - (c : ℝ)))
    _ = k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id]

private theorem shiftedSchutzChoose_eval_intCast (k : ℕ) (c z : ℤ) :
    (shiftedSchutzChoose k c).eval (z : ℝ) = polyChoose (z + c) k := by
  simp only [shiftedSchutzChoose, eval_mul, eval_C, eval_prod, eval_sub, eval_X, polyChoose,
    Int.cast_add, div_eq_mul_inv]
  rw [mul_comm ((k.factorial : ℝ)⁻¹)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem hasSum_schutzF_full_moment (k : ℕ) (t : ℝ) (c : ℤ) :
    HasSum (fun m : ℕ => poissonCoeff t m * polyChoose ((m : ℤ) + c) k)
      (newtonPoisson k t (fun z : ℤ => polyChoose (z + c) k) 0) := by
  have heval : (fun z : ℤ => (shiftedSchutzChoose k c).eval (z : ℝ)) =
      fun z : ℤ => polyChoose (z + c) k :=
    funext (shiftedSchutzChoose_eval_intCast k c)
  have h := (hasSum_newtonPoisson (shiftedSchutzChoose k c) k
    (shiftedSchutzChoose_natDegree_le k c) t 0).1
  rw [heval] at h
  apply h.congr_fun
  intro m
  rw [Int.cast_zero, zero_add]
  have hm := shiftedSchutzChoose_eval_intCast k c (m : ℤ)
  rw [Int.cast_natCast] at hm
  rw [hm]

end KPZDirectedLandscape.TASEP
