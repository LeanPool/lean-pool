/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PopulationSeamMarginal
public import LeanPool.C187.C187HarmonicMehlerMass
public import LeanPool.C187.C187OccupationGap

/-! # Finite cofactor density -/

@[expose] public section

open scoped BigOperators Nat

namespace C187.PassB

open C187.Occupation

noncomputable section

variable {n : ℕ}

/-- The longitudinal Vandermonde determinant after omitting one label. -/
def longitudinalSpectatorVandermonde (a : Fin (n + 1) → ℝ × ℝ) (q : Fin (n + 1)) : ℝ :=
  (Matrix.vandermonde fun i : Fin n => (a (q.succAbove i)).1).det

/-- The Slater minor with the given coordinate row and occupied orbital omitted. -/
def occupiedMinor (ωx : ℝ) (a : Fin (n + 1) → ℝ × ℝ) (q j : Fin (n + 1)) : ℝ :=
  (Matrix.of fun i k : Fin n =>
    normalizedHermiteOrbital ωx (j.succAbove k) (a (q.succAbove i)).1).det

/-- The printed finite occupied cofactor, with the second tied slot deleted. -/
def finiteOccupiedCofactor (ωx : ℝ) (a : Fin (n + 1) → ℝ × ℝ) (q j : Fin (n + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * occupiedMinor ωx a q j / longitudinalSpectatorVandermonde a q

/-- With zero-based slots, the deleted index has the first slot's one-based sign. -/
def finiteSeamPrefactor (ωy : ℝ) (a : Fin (n + 1) → ℝ × ℝ) (q : Fin (n + 1)) : ℝ :=
  (-1) ^ (q : ℕ) * longitudinalSpectatorVandermonde a q *
    ∏ i, normalizedHermiteOrbital ωy 0 (a i).2

/-- Eq. (Fnt), at the finite physical seam. The Mehler arguments here are in
endpoint-input order. -/
def finiteCofactorDensity (ωx ωy t : ℝ)
    (a : Fin (n + 1) → ℝ × ℝ) (p q : Fin (n + 1)) (r : ℝ × ℝ) : ℝ :=
  (harmonicMehlerAxis ωx t (a q).1 r.1 * normalizedHermiteOrbital ωy 0 r.2 /
    Real.sqrt ((n + 1).factorial : ℝ)) *
  (harmonicMehlerAxis ωy t (a q).2 r.2 / normalizedHermiteOrbital ωy 0 (a q).2 -
    harmonicMehlerAxis ωy t (a p).2 r.2 / normalizedHermiteOrbital ωy 0 (a p).2) *
  ∑ j, finiteOccupiedCofactor ωx a q j * Real.exp (t * planarOccupiedEnergy ωx ωy j) *
    normalizedHermiteOrbital ωx j r.1

private theorem populationEnergy_eq_fillingEnergy (ωx ωy : ℝ) (k : ℕ) :
    (∑ j : Fin k, planarOccupiedEnergy ωx ωy j) = fillingEnergy ωx ωy (groundFilling k) := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold fillingEnergy groundFilling
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  change planarOccupiedEnergy ωx ωy j = orbitalEnergy ωx ωy (j, 0)
  unfold planarOccupiedEnergy orbitalEnergy
  simp only [Nat.cast_zero, zero_add]
  ring

private theorem longitudinalHeatRows_update_det {ωx ωy t : ℝ}
    (a : Fin (n + 1) → ℝ × ℝ) (q : Fin (n + 1)) (r : ℝ × ℝ) :
    Real.exp (t * fillingEnergy ωx ωy (groundFilling (n + 1))) *
      ((longitudinalHeatRows ωx ωy t a).updateRow q
        (fun j => insertedLongitudinalRow ωx ωy t (a q).1 r j)).det =
      (harmonicMehlerAxis ωx t (a q).1 r.1 * normalizedHermiteOrbital ωy 0 r.2) *
      ∑ j : Fin (n + 1), (-1) ^ ((q : ℕ) + (j : ℕ)) * occupiedMinor ωx a q j *
        (Real.exp (t * planarOccupiedEnergy ωx ωy j) * normalizedHermiteOrbital ωx j r.1) := by
  let B := Matrix.of (fun i j : Fin (n + 1) => normalizedHermiteOrbital ωx j (a i).1)
  let D := Matrix.diagonal (fun j : Fin (n + 1) => Real.exp (-t * planarOccupiedEnergy ωx ωy j))
  let u (j : Fin (n + 1)) :=
    insertedLongitudinalRow ωx ωy t (a q).1 r j * Real.exp (t * planarOccupiedEnergy ωx ωy j)
  have hMat : (longitudinalHeatRows ωx ωy t a).updateRow q
      (fun j => insertedLongitudinalRow ωx ωy t (a q).1 r j) = B.updateRow q u * D := by
    ext i j
    by_cases he : i = q
    · subst i
      simp only [Matrix.updateRow_self, Matrix.mul_diagonal, D, u, mul_assoc,
        ← Real.exp_add]
      rw [show t * planarOccupiedEnergy ωx ωy j + -t * planarOccupiedEnergy ωx ωy j = 0 by ring,
        Real.exp_zero, mul_one]
    · simp only [Matrix.updateRow_ne he, Matrix.mul_diagonal, D, B, longitudinalHeatRows,
        Matrix.of_apply]
      exact mul_comm _ _
  have hD : D.det = Real.exp (-t * fillingEnergy ωx ωy (groundFilling (n + 1))) := by
    rw [Matrix.det_diagonal, ← Real.exp_sum, ← Finset.mul_sum,
      populationEnergy_eq_fillingEnergy]
  rw [hMat, Matrix.det_mul, hD]
  have hCancel : Real.exp (t * fillingEnergy ωx ωy (groundFilling (n + 1))) *
      Real.exp (-t * fillingEnergy ωx ωy (groundFilling (n + 1))) = 1 := by
    rw [← Real.exp_add, show t * fillingEnergy ωx ωy (groundFilling (n + 1)) +
      -t * fillingEnergy ωx ωy (groundFilling (n + 1)) = 0 by ring, Real.exp_zero]
  rw [mul_left_comm, hCancel, mul_one, Matrix.det_succ_row _ q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hminor : (B.updateRow q u).submatrix q.succAbove j.succAbove =
      Matrix.of fun i k : Fin n =>
        normalizedHermiteOrbital ωx (j.succAbove k) (a (q.succAbove i)).1 := by
    ext i k
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne _ _),
      B, Matrix.of_apply]
  rw [hminor, Matrix.updateRow_self]
  unfold occupiedMinor u insertedLongitudinalRow planarOccupiedOrbital
  ring

/-- Signed seam-prefactor times the manuscript density is the population's
summed marginal after removing its ground energy factor. -/
theorem reweighted_marginal_on_tie_eq_finiteCofactorDensity {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (a : Fin (n + 1) → ℝ × ℝ) {p q : Fin (n + 1)}
    (hpq : p ≠ q) (htie : (a p).1 = (a q).1)
    (hΔ : longitudinalSpectatorVandermonde a q ≠ 0) (r : ℝ × ℝ) :
    Real.exp (t * fillingEnergy ωx ωy (groundFilling (n + 1))) *
      (∑ i, populationMehlerMarginal ωx ωy t a i r) =
      finiteSeamPrefactor ωy a q * finiteCofactorDensity ωx ωy t a p q r := by
  let A := (Real.sqrt ((n + 1).factorial : ℝ))⁻¹ *
    ∏ i, normalizedHermiteOrbital ωy 0 (a i).2
  let Δy := harmonicMehlerAxis ωy t (a q).2 r.2 / normalizedHermiteOrbital ωy 0 (a q).2 -
    harmonicMehlerAxis ωy t (a p).2 r.2 / normalizedHermiteOrbital ωy 0 (a p).2
  let H := ((longitudinalHeatRows ωx ωy t a).updateRow q
    (fun j => insertedLongitudinalRow ωx ωy t (a q).1 r j)).det
  let E := fillingEnergy ωx ωy (groundFilling (n + 1))
  rw [sum_populationMehlerMarginal_on_tie hx hy ht a hpq htie]
  change Real.exp (t * E) * (A * Δy * H) = _
  rw [show Real.exp (t * E) * (A * Δy * H) = A * Δy * (Real.exp (t * E) * H) by ring,
    longitudinalHeatRows_update_det]
  unfold finiteSeamPrefactor finiteCofactorDensity A Δy
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold finiteOccupiedCofactor
  rw [pow_add]
  field_simp [hΔ]

end

end C187.PassB
