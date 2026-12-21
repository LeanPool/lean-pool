/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Each anchored antidifference raises the degree bound by at most one, as in MQR (2.16). -/

public section

namespace KPZDirectedLandscape.TASEP

theorem boundaryPolynomial_degree (centers : List ℤ) (c : ℤ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ centers.length ∧
      ∀ z : ℤ, boundaryPolynomial centers c z = p.eval (z : ℝ) := by
  induction centers with
  | nil =>
      refine ⟨Polynomial.C ((2 : ℝ) ^ (-c)), ?_, ?_⟩
      · rw [Polynomial.natDegree_C]
        exact le_rfl
      · intro z
        exact (Polynomial.eval_C).symm
  | cons a centers ih =>
      obtain ⟨p, hp, heval⟩ := ih
      obtain ⟨q, hq, hprimitive⟩ := anchoredDifferenceInverse_polynomial a p
      refine ⟨q, hq.trans (Nat.add_le_add_right hp 1), ?_⟩
      have hfun : boundaryPolynomial centers c = fun z : ℤ => p.eval (z : ℝ) :=
        funext heval
      intro z
      change anchoredDifferenceInverse a (boundaryPolynomial centers c) z = q.eval (z : ℝ)
      rw [hfun, hprimitive]

end KPZDirectedLandscape.TASEP
