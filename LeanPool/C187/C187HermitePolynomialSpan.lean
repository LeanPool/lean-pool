/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundVandermonde
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Hermite polynomial span -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace C187.PassB

noncomputable section

/-- The real Hermite polynomial composed with the given affine coordinate change. -/
def realScaledHermitePolynomial (a b : ℝ) (n : ℕ) : ℝ[X] :=
  ((hermite n).map (Int.castRingHom ℝ)).comp (C a + C b * X)

theorem eval_realScaledHermitePolynomial (a b : ℝ) (n : ℕ) (z : ℝ) :
    (realScaledHermitePolynomial a b n).eval z = aeval (a + b * z) (hermite n) := by
  simp [realScaledHermitePolynomial, eval_map, aeval_def]

theorem natDegree_realScaledHermitePolynomial_le (a b : ℝ) (n : ℕ) :
    (realScaledHermitePolynomial a b n).natDegree ≤ n := by
  unfold realScaledHermitePolynomial
  have hlinear : (C a + C b * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le (p := C b) (q := X)).trans (by simp)
  exact natDegree_comp_le.trans (by
    calc
      _ ≤ (hermite n).natDegree * 1 :=
        Nat.mul_le_mul natDegree_map_le hlinear
      _ = n := by rw [natDegree_hermite, mul_one])

/-- The Hermite polynomial factor of the normalized oscillator orbital. -/
def realNormalizedHermitePolynomial (ω : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
    realScaledHermitePolynomial 0 (Real.sqrt (2 * ω)) n

theorem eval_realNormalizedHermitePolynomial (ω : ℝ) (n : ℕ) (z : ℝ) :
    (realNormalizedHermitePolynomial ω n).eval z * Real.exp (-ω / 2 * z ^ 2) =
      normalizedHermiteOrbital ω n z := by
  unfold realNormalizedHermitePolynomial normalizedHermiteOrbital hermiteOrbital
  rw [eval_mul, eval_C, eval_realScaledHermitePolynomial, zero_add]
  change (Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
    aeval (Real.sqrt (2 * ω) * z) (hermite n) * Real.exp (-ω / 2 * z ^ 2) =
    (Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
      (aeval (Real.sqrt (2 * ω) * z) (hermite n) * Real.exp (-ω / 2 * z ^ 2))
  ring

private theorem natDegree_realNormalizedHermitePolynomial_le (ω : ℝ) (n : ℕ) :
    (realNormalizedHermitePolynomial ω n).natDegree ≤ n := by
  unfold realNormalizedHermitePolynomial
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_realScaledHermitePolynomial_le _ _ _

private theorem hermiteEvaluation_det_ne_zero {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (nodes : Fin (n + 1) → ℝ) (hnodes : Function.Injective nodes) :
    (Matrix.of fun i j : Fin (n + 1) => normalizedHermiteOrbital ω j (nodes i)).det ≠ 0 := by
  rw [normalizedHermite_det_eq_printed (Nat.succ_le_succ (Nat.zero_le n)) hω]
  have hC : oscillatorSlaterConstant ω (n + 1) ≠ 0 := by
    unfold oscillatorSlaterConstant
    positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hC) (Real.exp_ne_zero _))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hnodes)

private theorem fin_realNodes_injective (n : ℕ) :
    Function.Injective (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) := by
  intro a b h
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) h

/-- Every degree-at-most-n polynomial times the oscillator Gaussian is exactly
in the finite span of the n+1 occupied normalized orbitals. -/
theorem polynomialGaussian_mem_occupiedSpan {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → ℝ, ∀ z,
      (∑ j, c j * normalizedHermiteOrbital ω j z) = P.eval z * Real.exp (-ω / 2 * z ^ 2) := by
  let nodes (i : Fin (n + 1)) : ℝ := i
  have hnodes : Function.Injective nodes := fin_realNodes_injective n
  let M := Matrix.of (fun i j : Fin (n + 1) => normalizedHermiteOrbital ω j (nodes i))
  have hsurj : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr
        (hermiteEvaluation_det_ne_zero hω nodes hnodes)))
  obtain ⟨c, hc⟩ := hsurj (fun i => P.eval (nodes i) * Real.exp (-ω / 2 * (nodes i) ^ 2))
  refine ⟨c, ?_⟩
  let Q : ℝ[X] := ∑ j, C (c j) * realNormalizedHermitePolynomial ω j
  have hQeval (z : ℝ) : Q.eval z * Real.exp (-ω / 2 * z ^ 2) =
      ∑ j, c j * normalizedHermiteOrbital ω j z := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, mul_assoc,
      eval_realNormalizedHermitePolynomial]
  have hQNat : Q.natDegree ≤ n := by
    apply (natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro j _
    exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact (natDegree_realNormalizedHermitePolynomial_le _ _).trans (Nat.le_of_lt_succ j.isLt))
  have hdeg (R : ℝ[X]) (hR : R.natDegree ≤ n) :
      R.degree < (Finset.univ : Finset (Fin (n + 1))).card :=
    degree_le_natDegree.trans_lt (by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hR)
  have hQP : Q = P := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnodes.injOn (hdeg Q hQNat)
        (hdeg P hP)
    intro i _
    have hnode := congrFun hc i
    change (∑ j : Fin (n + 1), normalizedHermiteOrbital ω j (nodes i) * c j) =
      P.eval (nodes i) * Real.exp (-ω / 2 * (nodes i) ^ 2) at hnode
    apply mul_right_cancel₀ (show Real.exp (-ω / 2 * (nodes i) ^ 2) ≠ 0 from Real.exp_ne_zero _)
    rw [hQeval, ← hnode]
    simp only [mul_comm]
  intro z
  rw [← hQeval, hQP]

/-- The occupied orbital functions determine their coefficient vector uniquely. -/
theorem occupiedOrbital_coefficients_unique {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (c d : Fin (n + 1) → ℝ)
    (h : ∀ z, (∑ j, c j * normalizedHermiteOrbital ω j z) =
      ∑ j, d j * normalizedHermiteOrbital ω j z) : c = d := by
  let nodes (i : Fin (n + 1)) : ℝ := i
  let M := Matrix.of (fun i j : Fin (n + 1) => normalizedHermiteOrbital ω j (nodes i))
  apply Matrix.mulVec_injective_of_det_ne_zero
    (hermiteEvaluation_det_ne_zero hω nodes (fin_realNodes_injective n))
  funext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using h (nodes i)

end

end C187.PassB
