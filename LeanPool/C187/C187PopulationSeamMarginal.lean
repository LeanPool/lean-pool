/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PopulationMehlerDeterminant
public import LeanPool.C187.C187SeamRowCancellation

/-! # Population seam marginal -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

/-- Integrate out every slot except the particle carrying the insertion. -/
def populationMehlerMarginal {n : ℕ} (ωx ωy t : ℝ)
    (a : Fin (n + 1) → ℝ × ℝ) (p : Fin (n + 1)) (r : ℝ × ℝ) : ℝ :=
  ∫ q : Fin n → ℝ × ℝ,
    (∏ i, planarOscillatorMehler ωx ωy t (a i)
      (Fin.insertNth (α := fun _ => ℝ × ℝ) p r q i)) *
      populationSlater ωx ωy (Fin.insertNth (α := fun _ => ℝ × ℝ) p r q)

private theorem transverse_ground_ne_zero {ω : ℝ} (hω : 0 < ω) (y : ℝ) :
    normalizedHermiteOrbital ω 0 y ≠ 0 := by
  rw [normalizedHermiteOrbital_ground_eq_transverse ω hω y]
  unfold transverseOscillatorOrbital
  exact mul_ne_zero (Real.rpow_pos_of_pos (div_pos hω Real.pi_pos) _).ne' (Real.exp_ne_zero _)

/-- The longitudinal occupied matrix with the one-particle heat factors on its columns. -/
def longitudinalHeatRows {n : ℕ} (ωx ωy t : ℝ) (a : Fin n → ℝ × ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-t * planarOccupiedEnergy ωx ωy j) *
    normalizedHermiteOrbital ωx j (a i).1

/-- An occupied orbital row multiplied by the longitudinal heat factor. -/
def insertedLongitudinalRow (ωx ωy t : ℝ) (ξ : ℝ) (r : ℝ × ℝ) (j : ℕ) : ℝ :=
  harmonicMehlerAxis ωx t ξ r.1 * planarOccupiedOrbital ωx ωy j r

private theorem populationMehlerMarginal_eq {n : ℕ} {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (a : Fin (n + 1) → ℝ × ℝ) (p : Fin (n + 1)) (r : ℝ × ℝ) :
    populationMehlerMarginal ωx ωy t a p r =
      ((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ *
        ∏ i, normalizedHermiteOrbital ωy 0 (a i).2) *
      ((longitudinalHeatRows ωx ωy t a).updateRow p
        ((harmonicMehlerAxis ωy t (a p).2 r.2 / normalizedHermiteOrbital ωy 0 (a p).2) •
          fun j : Fin (n + 1) => insertedLongitudinalRow ωx ωy t (a p).1 r j)).det := by
  let f (i j : Fin (n + 1)) (z : ℝ × ℝ) :=
    planarOscillatorMehler ωx ωy t (a i) z * planarOccupiedOrbital ωx ωy j z
  have hrow (i j : Fin (n + 1)) :=
    planarMehler_occupiedOrbital hx hy ht (a i) (j : ℕ)
  unfold populationMehlerMarginal
  simp_rw [kernel_mul_populationSlater (Nat.succ_le_succ (Nat.zero_le n)) hx hy]
  rw [integral_const_mul]
  change (Real.sqrt ((n + 1).factorial : ℝ))⁻¹ * (∫ q : Fin n → ℝ × ℝ,
    (Matrix.of fun i j => f i j (Fin.insertNth (α := fun _ => ℝ × ℝ) p r q i)).det
      ∂(Measure.pi fun _ => volume)) = _
  rw [integral_rowDet_marginal f (fun i j => (hrow i j).1)]
  let d (i : Fin (n + 1)) := normalizedHermiteOrbital ωy 0 (a i).2
  let L := longitudinalHeatRows ωx ωy t a
  let v : Fin (n + 1) → ℝ := (harmonicMehlerAxis ωy t (a p).2 r.2 / d p) •
    fun j : Fin (n + 1) => insertedLongitudinalRow ωx ωy t (a p).1 r j
  have hmatrix : (Matrix.of fun i j => ∫ q, f i j q) = Matrix.diagonal d * L := by
    ext i j
    simp only [f, Matrix.of_apply]
    rw [(hrow i j).2]
    simp only [Matrix.diagonal_mul, d, L, longitudinalHeatRows, planarOccupiedOrbital,
      Matrix.of_apply]
    ring
  have hv : (fun j => f p j r) = d p • v := by
    funext j
    simp only [f, v, Pi.smul_apply, smul_eq_mul, planarOscillatorMehler, insertedLongitudinalRow]
    have hd : d p ≠ 0 := transverse_ground_ne_zero hy _
    field_simp [hd]
  rw [hmatrix, hv, det_updateRow_of_diagonal_mul]
  ring

/-- On a longitudinal tie only the two seam labels contribute to the summed
one-body marginal, with the precise transverse difference. -/
theorem sum_populationMehlerMarginal_on_tie {n : ℕ} {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (a : Fin (n + 1) → ℝ × ℝ) {p q : Fin (n + 1)}
    (hpq : p ≠ q) (htie : (a p).1 = (a q).1) (r : ℝ × ℝ) :
    (∑ i, populationMehlerMarginal ωx ωy t a i r) =
      ((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ *
        ∏ i, normalizedHermiteOrbital ωy 0 (a i).2) *
      ((harmonicMehlerAxis ωy t (a q).2 r.2 / normalizedHermiteOrbital ωy 0 (a q).2) -
        (harmonicMehlerAxis ωy t (a p).2 r.2 / normalizedHermiteOrbital ωy 0 (a p).2)) *
      ((longitudinalHeatRows ωx ωy t a).updateRow q
        (fun j => insertedLongitudinalRow ωx ωy t (a q).1 r j)).det := by
  simp_rw [populationMehlerMarginal_eq hx hy ht, ← Finset.mul_sum]
  rw [sum_updateRow_det_on_tie _ hpq ?_ _ _ ?_]
  · ring
  · funext j
    simp only [longitudinalHeatRows, Matrix.of_apply, htie]
  · funext j
    rw [htie]

end

end C187.PassB
