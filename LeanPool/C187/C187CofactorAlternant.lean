/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FiniteCofactorDensity
public import Mathlib.GroupTheory.Perm.Fin

/-! # Cofactor alternant -/

@[expose] public section

open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

private theorem det_vandermonde_cons {n : ℕ} (z : ℝ) (x : Fin n → ℝ) :
    (Matrix.vandermonde (Fin.cons z x)).det =
      (∏ i, (x i - z)) * (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ]
  congr 1
  · have hset : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
      ext j
      cases j using Fin.cases <;> simp
    rw [hset, Finset.prod_map]
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    have hset : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
      ext j
      cases j using Fin.cases <;> simp
    rw [hset, Finset.prod_map]
    rfl

private theorem det_vandermonde_insertNth {n : ℕ} (q : Fin (n + 1))
    (z : ℝ) (x : Fin n → ℝ) :
    (Matrix.vandermonde (Fin.insertNth (α := fun _ => ℝ) q z x)).det =
      (-1) ^ (q : ℕ) * ((∏ i, (x i - z)) * (Matrix.vandermonde x).det) := by
  let Y := Fin.insertNth (α := fun _ => ℝ) q z x
  have hmat : Matrix.vandermonde Y =
      (Matrix.vandermonde (Fin.cons z x)).submatrix q.cycleRange id := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq]
    rw [Fin.cons_apply_cycleRange]
  rw [hmat, Matrix.det_permute, Fin.sign_cycleRange, det_vandermonde_cons]
  simp

/-- The occupied minors reconstruct the exact finite longitudinal alternant
in Eq. (alternant), including its spectator Gaussian and the printed sign. -/
theorem sum_finiteOccupiedCofactor_eq_alternant {n : ℕ} {ωx : ℝ} (hx : 0 < ωx)
    (a : Fin (n + 1) → ℝ × ℝ) (q : Fin (n + 1))
    (hΔ : longitudinalSpectatorVandermonde a q ≠ 0) (z : ℝ) :
    (∑ j, finiteOccupiedCofactor ωx a q j * normalizedHermiteOrbital ωx j z) =
      (-1) ^ n * (Real.sqrt ((n + 1).factorial : ℝ) * oscillatorSlaterConstant ωx (n + 1)) *
        Real.exp (-ωx * ((∑ i : Fin n, (a (q.succAbove i)).1 ^ 2) + z ^ 2) / 2) *
        ∏ i : Fin n, (z - (a (q.succAbove i)).1) := by
  let x (i : Fin n) := (a (q.succAbove i)).1
  let y := Fin.insertNth (α := fun _ => ℝ) q z x
  let B := Matrix.of (fun i j : Fin (n + 1) => normalizedHermiteOrbital ωx j (y i))
  let D := longitudinalSpectatorVandermonde a q
  have hD : D = (Matrix.vandermonde x).det := rfl
  have hsign : ((-1 : ℝ) ^ (q : ℕ)) ≠ 0 := by positivity
  have hLaplace : B.det =
      ((-1 : ℝ) ^ (q : ℕ) * D) *
        (∑ j, finiteOccupiedCofactor ωx a q j * normalizedHermiteOrbital ωx j z) := by
    rw [Matrix.det_succ_row B q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hminor : B.submatrix q.succAbove j.succAbove =
        Matrix.of fun i k : Fin n =>
          normalizedHermiteOrbital ωx (j.succAbove k) (a (q.succAbove i)).1 := by
      ext i k
      simp only [B, Matrix.submatrix_apply, Matrix.of_apply, y, Fin.insertNth_apply_succAbove, x]
    rw [hminor]
    simp only [B, Matrix.of_apply, y, Fin.insertNth_apply_same, pow_add]
    unfold finiteOccupiedCofactor occupiedMinor
    field_simp [show D ≠ 0 from hΔ]
    rfl
  have hxpow : (∑ i, y i ^ 2) = (∑ i, x i ^ 2) + z ^ 2 := by
    rw [q.sum_univ_succAbove]
    simp only [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_comm]
  have hspect : (∏ i, (x i - z)) = (-1 : ℝ) ^ n * ∏ i, (z - x i) := by
    simp_rw [show ∀ u : ℝ, u - z = (-1) * (z - u) by intro u; ring, Finset.prod_mul_distrib]
    simp
  have hdet := normalizedHermite_det_eq_printed (Nat.succ_le_succ (Nat.zero_le n)) hx y
  change B.det = _ at hdet
  rw [hLaplace, hxpow, show y = Fin.insertNth (α := fun _ => ℝ) q z x from rfl,
    det_vandermonde_insertNth, hspect, ← hD] at hdet
  apply mul_left_cancel₀ (mul_ne_zero hsign (show D ≠ 0 from hΔ))
  convert hdet using 1
  ring

end

end C187.PassB
