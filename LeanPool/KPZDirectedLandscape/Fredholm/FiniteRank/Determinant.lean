/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.FiniteRank.Admissible
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The finite-rank Fredholm determinant

The signed Fredholm terms are the coefficients of the principal-minor
polynomial multiplied by powers of `-1`. Evaluating that polynomial gives the
determinant of the identity minus the matrix of cross integrals.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

section FiniteRank

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} [SigmaFinite μ] {r : ℕ}

private theorem eval_det_add_X_smul_neg_one (B : Matrix (Fin r) (Fin r) 𝕜) :
    (1 + (Polynomial.X : Polynomial 𝕜) • B.map Polynomial.C).det.eval (-1) =
      (1 - B).det := by
  let eval := Polynomial.evalRingHom (-1 : 𝕜)
  have hmap : eval.mapMatrix ((Polynomial.X : Polynomial 𝕜) • B.map Polynomial.C) = -B := by
    ext i j
    simp only [eval, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, neg_one_mul, Matrix.neg_apply]
  change eval (1 + (Polynomial.X : Polynomial 𝕜) • B.map Polynomial.C).det = _
  rw [RingHom.map_det, map_add, map_one, hmap, ← sub_eq_add_neg]

theorem detOneSub_finiteRankKernel (f g : Fin r → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun x => g i x * f j x) μ) :
    detOneSub (⟨finiteRankKernel f g, isAdmissible_finiteRankKernel f g hfg⟩ :
      Kernel 𝕜 μ) =
      (1 - (Matrix.of fun i j => ∫ x, g i x * f j x ∂μ) : Matrix (Fin r) (Fin r) 𝕜).det := by
  let K : Kernel 𝕜 μ := ⟨finiteRankKernel f g, isAdmissible_finiteRankKernel f g hfg⟩
  let B : Matrix (Fin r) (Fin r) 𝕜 := Matrix.of fun i j => ∫ x, g i x * f j x ∂μ
  let p := (1 + (Polynomial.X : Polynomial 𝕜) • B.map Polynomial.C).det
  have hcoeff_zero (k : ℕ) (hk : r < k) : p.coeff k = 0 := by
    have hEmpty : (Finset.univ : Finset (Fin r)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_univ, Fintype.card_fin] using hk)
    simp only [p, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, hEmpty, Finset.sum_empty]
  have hdegree : p.natDegree < r + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_zero)
  have hterm (k : ℕ) : term K k = p.coeff k * (-1 : 𝕜) ^ k := by
    have hfac : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    change ((-1 : 𝕜) ^ k / (k.factorial : 𝕜)) *
      (∫ z, minor (finiteRankKernel f g) z ∂tupleMeasure μ k) = _
    rw [integral_finiteRankKernel_minor f g hfg, ← mul_assoc, div_mul_cancel₀ _ hfac,
      mul_comm ((-1 : 𝕜) ^ k)]
    exact congrArg (· * (-1 : 𝕜) ^ k) (Matrix.coeff_det_one_add_X_smul_eq_sum_minors B k).symm
  have hterm_zero (k : ℕ) (hk : k ∉ Finset.range (r + 1)) : term K k = 0 := by
    have hrk : r < k := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))
    rw [hterm, hcoeff_zero k hrk, zero_mul]
  change (∑' k, term K k) = (1 - B).det
  calc
    _ = ∑ k ∈ Finset.range (r + 1), term K k :=
      tsum_eq_sum hterm_zero
    _ = p.eval (-1) := by
      rw [Polynomial.eval_eq_sum_range' hdegree]
      exact Finset.sum_congr rfl fun k _ => hterm k
    _ = (1 - B).det := eval_det_add_X_smul_neg_one B

end FiniteRank

end KPZDirectedLandscape.Fredholm
