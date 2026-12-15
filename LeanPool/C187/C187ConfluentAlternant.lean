/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CofactorAlternant
public import Mathlib.LinearAlgebra.Lagrange

/-! # Confluent alternant -/

@[expose] public section

open Polynomial
open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

/-- The interpolation weights to evaluate a polynomial of degree at most `n` at zero. -/
def seamInterpolationWeight {n : ℕ} (α : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (Lagrange.basis Finset.univ α i).eval 0

private theorem affineFactor_natDegree_le (a b : ℝ) : (C a - C b * X).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact (natDegree_mul_le (p := C b) (q := X)).trans (by simp)

theorem interpolation_affine_product_at_zero {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : Function.Injective α) (z : ℝ) (s : Fin n → ℝ) :
    (∑ i, seamInterpolationWeight α i * ∏ j, (z - α i * s j)) = z ^ n := by
  let F : ℝ[X] := ∏ j : Fin n, (C z - C (s j) * X)
  have hsum : (∑ j : Fin n, (C z - C (s j) * X).natDegree) ≤ n := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (g := fun _ => 1) fun j _ => affineFactor_natDegree_le z (s j))
  have hdegree : F.natDegree ≤ n := (natDegree_prod_le Finset.univ _).trans hsum
  have hstrict : F.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    exact degree_le_natDegree.trans_lt (by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hdegree)
  have hi := congrArg (fun f : ℝ[X] => f.eval 0) (Lagrange.eq_interpolate hα.injOn hstrict)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hi
  have hF (a : ℝ) : F.eval a = ∏ j, (z - a * s j) := by
    simp only [F, eval_prod, eval_sub, eval_C, eval_mul, eval_X, mul_comm]
  simp only [hF, zero_mul, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hi
  simpa only [seamInterpolationWeight, mul_comm] using hi.symm

/-- A finite cofactor with its spectator Gaussian factored out. -/
def scaledOccupiedCofactor {n : ℕ} (ω : ℝ) (a : Fin (n + 1) → ℝ × ℝ)
    (q j : Fin (n + 1)) : ℝ :=
  Real.exp (ω * (∑ i : Fin n, (a (q.succAbove i)).1 ^ 2) / 2) *
    finiteOccupiedCofactor ω a q j

/-- The neighboring finite seam has the exact affine spectator coordinates.
The removed slot remains at the tie, and all transverse coordinates are fixed. -/
def affineSeamGeometry {n : ℕ} (q : Fin (n + 1)) (ξ ε : ℝ)
    (s : Fin n → ℝ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ × ℝ :=
  Fin.insertNth (α := fun _ => ℝ × ℝ) q (ξ, y q)
    (fun i => (ξ + ε * s i, y (q.succAbove i)))

theorem affineSeamGeometry_nonsingular {n : ℕ} {q : Fin (n + 1)} (ξ : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {s : Fin n → ℝ} (hs : Function.Injective s)
    (y : Fin (n + 1) → ℝ) :
    longitudinalSpectatorVandermonde (affineSeamGeometry q ξ ε s y) q ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  simp only [affineSeamGeometry, Fin.insertNth_apply_succAbove] at h
  apply hs
  exact mul_left_cancel₀ hε (add_left_cancel h)

theorem affineSeamGeometry_tie {n : ℕ} {p q : Fin (n + 1)}
    (ξ ε : ℝ) (s : Fin n → ℝ) (y : Fin (n + 1) → ℝ)
    (h : ∃ i : Fin n, q.succAbove i = p ∧ s i = 0) :
    (affineSeamGeometry q ξ ε s y p).1 = ξ ∧
      (affineSeamGeometry q ξ ε s y q).1 = ξ ∧
      (affineSeamGeometry q ξ ε s y p).2 = y p ∧
      (affineSeamGeometry q ξ ε s y q).2 = y q := by
  obtain ⟨i, hi, hzero⟩ := h
  rw [← hi]
  simp [affineSeamGeometry, hzero]

/-- The finite linear combination of exact cofactor vectors used for
the confluent point. It only samples nondegenerate finite geometries. -/
def interpolatedSeamCofactor {n : ℕ} (ω : ℝ) (q : Fin (n + 1)) (ξ : ℝ)
    (s : Fin n → ℝ) (y : Fin (n + 1) → ℝ) (α : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ i, seamInterpolationWeight α i *
    scaledOccupiedCofactor ω (affineSeamGeometry q ξ (α i) s y) q j

/-- Algebraic confluence. The exactly interpolated coefficients in the
occupied Hermite basis produce the pure longitudinal power at the seam. -/
theorem interpolatedSeamCofactor_eq_confluent_power {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (q : Fin (n + 1)) (ξ z : ℝ) {s : Fin n → ℝ} (hs : Function.Injective s)
    (y : Fin (n + 1) → ℝ) {α : Fin (n + 1) → ℝ} (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) :
    (∑ j, interpolatedSeamCofactor ω q ξ s y α j * normalizedHermiteOrbital ω j z) =
      (-1) ^ n * (Real.sqrt ((n + 1).factorial : ℝ) * oscillatorSlaterConstant ω (n + 1)) *
        Real.exp (-ω * z ^ 2 / 2) * (z - ξ) ^ n := by
  let Cn := (-1) ^ n * (Real.sqrt ((n + 1).factorial : ℝ) * oscillatorSlaterConstant ω (n + 1))
  let G := Real.exp (-ω * z ^ 2 / 2)
  have hsample (i : Fin (n + 1)) :
      (∑ j, scaledOccupiedCofactor ω (affineSeamGeometry q ξ (α i) s y) q j *
        normalizedHermiteOrbital ω j z) = Cn * G * ∏ j, (z - ξ - α i * s j) := by
    let a := affineSeamGeometry q ξ (α i) s y
    simp only [scaledOccupiedCofactor, mul_assoc, ← Finset.mul_sum]
    rw [sum_finiteOccupiedCofactor_eq_alternant hω a q
      (affineSeamGeometry_nonsingular ξ (hα0 i) hs y)]
    have hsp (j : Fin n) : (a (q.succAbove j)).1 = ξ + α i * s j := by
      simp only [a, affineSeamGeometry, Fin.insertNth_apply_succAbove]
    change Real.exp (ω * (∑ j : Fin n, (a (q.succAbove j)).1 ^ 2) / 2) *
      (Cn * Real.exp (-ω * ((∑ j : Fin n, (a (q.succAbove j)).1 ^ 2) + z ^ 2) / 2) *
        ∏ j : Fin n, (z - (a (q.succAbove j)).1)) = _
    let S := ∑ j : Fin n, (a (q.succAbove j)).1 ^ 2
    rw [show Real.exp (ω * S / 2) * (Cn * Real.exp (-ω * (S + z ^ 2) / 2) *
        ∏ j : Fin n, (z - (a (q.succAbove j)).1)) =
        Cn * (Real.exp (ω * S / 2) * Real.exp (-ω * (S + z ^ 2) / 2)) *
          ∏ j : Fin n, (z - (a (q.succAbove j)).1) by ring,
      ← Real.exp_add, show ω * S / 2 + -ω * (S + z ^ 2) / 2 = -ω * z ^ 2 / 2 by ring]
    simp_rw [hsp, sub_add_eq_sub_sub]
    simp only [G, mul_assoc]
  simp only [interpolatedSeamCofactor, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hsample]
  change (∑ i, seamInterpolationWeight α i * (Cn * G * ∏ j, (z - ξ - α i * s j))) = _
  simp_rw [show ∀ A P : ℝ, A * (Cn * G * P) = Cn * G * (A * P) by intro A P; ring]
  rw [← Finset.mul_sum, interpolation_affine_product_at_zero hα]
  simp only [Cn, G, mul_assoc]

end

end C187.PassB
