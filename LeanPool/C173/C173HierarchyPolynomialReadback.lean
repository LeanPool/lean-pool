/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HierarchyNativeTuple
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact reification of one common real interpolation polynomial and the
separate signed rank-one correction into the literal Wick basis. -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace C173.Hierarchy

open Call40 Pathwise Polynomial

/-- Canonical interpolation basis: the constant matrix coefficient, the
single explicit all-ones correction, and all positive exponents through
the actual polynomial degree, with no arbitrary truncation hypothesis. -/
def interpolationTerms {L : Type} (p : L → L → ℝ[X]) (a b : L) : List CovBasis :=
  .identity :: .allOnes :: List.ofFn (fun j : Fin (p a b).natDegree ↦ .walk j.val)

/-- Coefficients of the literal common polynomial plus the separately
retained all-ones correction. The walk k has exponent k+1. -/
def interpolationWeight {L : Type} (p : L → L → ℝ[X]) (j : L → L → ℝ)
    (a b : L) : CovBasis → ℝ
  | .identity => (p a b).coeff 0
  | .allOnes => j a b
  | .walk k => (p a b).coeff (k+1)

private theorem adjacency_power_cast {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) (u v : U) :
    ((G.adjMatrix ℕ ^ k) u v : ℝ) = (G.adjMatrix ℝ ^ k) u v := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  norm_num

/-- The actual matrix entry of the common spectral polynomial, plus the
separate constant entry from the global bright subtraction, is exactly
the finite covariance expanded by the verified Wick cancellation. -/
theorem interpolation_polynomial_readback {c : ℕ} {U : Type} [Fintype U]
    [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj] (site : Fin c → U)
    (p : (Fin c × Bool) → (Fin c × Bool) → ℝ[X])
    (j : (Fin c × Bool) → (Fin c × Bool) → ℝ) (a b : Fin c × Bool) :
    polynomialCov G site (interpolationTerms p) (interpolationWeight p j) a b =
      (Polynomial.aeval (G.adjMatrix ℝ) (p a b)) (site a.1) (site b.1) + j a b := by
  let u := site a.1
  let v := site b.1
  let A := G.adjMatrix ℝ
  unfold polynomialCov interpolationTerms interpolationWeight
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    adjacency_power_cast]
  change (p a b).coeff 0 * (if u = v then 1 else 0) +
      (j a b + ∑ n : Fin (p a b).natDegree,
        (p a b).coeff (n.val+1) * (A ^ (n.val+1)) u v) =
    (Polynomial.aeval A (p a b)) u v + j a b
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pow_zero, Matrix.one_apply]
  let f (n : ℕ) := (p a b).coeff (n+1) * (A ^ (n+1)) u v
  change ((p a b).coeff 0 * if u = v then 1 else 0) +
      (j a b + ∑ n : Fin (p a b).natDegree, f n.val) =
    ((∑ n ∈ Finset.range (p a b).natDegree, f n) +
      ((p a b).coeff 0 * if u = v then 1 else 0)) + j a b
  rw [Fin.sum_univ_eq_sum_range]
  ring

/-- Build the native tuple readback from an actual simultaneous
adjacency-polynomial identity. No coefficient arrays or supports remain
to be specified by the caller. -/
theorem hierarchyLegReadback_of_aeval {c : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    {H : ℝ} (G : SimpleGraph U) [DecidableRel G.Adj]
    (K : Matrix U U ℝ) (μ : Measure (StatePath U H)) (t : Fin c → Horizon H)
    (m : Fin c × Bool → ℝ)
    (p : (Fin c × Bool) → (Fin c × Bool) → ℝ[X])
    (j : (Fin c × Bool) → (Fin c × Bool) → ℝ)
    (hMean : ∀ site : Fin c → U, ∀ a, (∫ x, hierarchyLegs K site t x a ∂μ) = m a)
    (hCov : ∀ (site : Fin c → U) a b,
      cov[fun x ↦ hierarchyLegs K site t x a, fun x ↦ hierarchyLegs K site t x b; μ] =
        (Polynomial.aeval (G.adjMatrix ℝ) (p a b)) (site a.1) (site b.1) + j a b) :
    HierarchyLegReadback G K μ t m (interpolationTerms p) (interpolationWeight p j) := by
  intro site
  refine ⟨hMean site, fun a b ↦ ?_⟩
  rw [hCov site a b, interpolation_polynomial_readback]

end C173.Hierarchy
