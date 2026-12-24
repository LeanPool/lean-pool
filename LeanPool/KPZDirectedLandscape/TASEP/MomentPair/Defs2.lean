/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree2
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Degree bounds for the boundary row and its finite Newton evolution. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Polynomial

theorem phi_boundary_polynomial_degree {N : ℕ} (y : Config N) (n j : Fin N) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n.val - j.val ∧ ∀ z : ℤ,
      boundaryPolynomial ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) z =
        p.eval (z : ℝ) := by
  rw [boundary_particle_centers_eq_ofFn]
  simpa only [List.length_ofFn] using
    boundaryPolynomial_degree (List.ofFn fun l : Fin (n.val - j.val) =>
      y.val ⟨n.val - l.val, by omega⟩) (y.val j)

private theorem phi_newtonPoisson_polynomial (p : Polynomial ℝ) (d : ℕ)
    (hp : p.natDegree ≤ d) (t : ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ z : ℤ, newtonPoisson d t (fun w : ℤ => p.eval (w : ℝ)) z = q.eval (z : ℝ) := by
  let q := ∑ j ∈ Finset.range (d + 1), C (t ^ j / (j.factorial : ℝ)) *
    (∑ i ∈ Finset.range (j + 1),
      C ((-1 : ℝ) ^ (j - i) * (j.choose i : ℝ)) * p.comp (X + C (i : ℝ)))
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
    intro i _
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rwa [natDegree_X_add_C, mul_one]
  · intro z
    simp only [q, newtonPoisson, eval_finsetSum, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, Int.cast_add, Int.cast_natCast]

/-- After removing the geometric weight, the dual mode has degree at most its mode index. -/
theorem phi_mode_polynomial {N : ℕ} (t : ℝ) (y : Config N) (n j : Fin N) (hj : j ≤ n) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n.val - j.val ∧
      ∀ z : ℤ, phiMode t y n j hj z = (2 : ℝ) ^ z * p.eval (z : ℝ) := by
  obtain ⟨p, hp, heval⟩ := phi_boundary_polynomial_degree y n j
  obtain ⟨q, hq, hmoment⟩ := phi_newtonPoisson_polynomial p _ hp (-t)
  refine ⟨q, hq, fun z => ?_⟩
  rw [phiMode, funext heval, hmoment]

end KPZDirectedLandscape.TASEP
