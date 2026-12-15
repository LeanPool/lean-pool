/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DeterminantProductIntegral
public import LeanPool.C187.C187GroundVandermonde
public import LeanPool.C187.C187HarmonicMehlerAxis

/-! # Population Mehler determinant -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

/-- The physical planar one-particle heat kernel, in endpoint/input order. -/
def planarOscillatorMehler (ωx ωy t : ℝ) (a r : ℝ × ℝ) : ℝ :=
  harmonicMehlerAxis ωx t a.1 r.1 * harmonicMehlerAxis ωy t a.2 r.2

/-- One population's literal longitudinally filled ground wavefunction. -/
def populationSlater {n : ℕ} (ωx ωy : ℝ) (q : Fin n → ℝ × ℝ) : ℝ :=
  oscillatorSlater ωx ωy (fun i => (q i).1) (fun i => (q i).2)

/-- The stated occupied orbital, with the transverse oscillator in its ground mode. -/
def planarOccupiedOrbital (ωx ωy : ℝ) (j : ℕ) (r : ℝ × ℝ) : ℝ :=
  normalizedHermiteOrbital ωx j r.1 * normalizedHermiteOrbital ωy 0 r.2

/-- The planar oscillator energy at longitudinal level j and transverse level zero. -/
def planarOccupiedEnergy (ωx ωy : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * ωx + ωy / 2

theorem planarMehler_occupiedOrbital {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : ℝ × ℝ) (j : ℕ) :
    Integrable (fun r => planarOscillatorMehler ωx ωy t a r *
      planarOccupiedOrbital ωx ωy j r) ∧
    (∫ r, planarOscillatorMehler ωx ωy t a r * planarOccupiedOrbital ωx ωy j r) =
      Real.exp (-t * planarOccupiedEnergy ωx ωy j) * planarOccupiedOrbital ωx ωy j a := by
  have hX := harmonicMehlerAxis_normalizedHermite hx ht j a.1
  have hY := harmonicMehlerAxis_normalizedHermite hy ht 0 a.2
  have hfactor (r : ℝ × ℝ) : planarOscillatorMehler ωx ωy t a r *
      planarOccupiedOrbital ωx ωy j r =
      (harmonicMehlerAxis ωx t a.1 r.1 * normalizedHermiteOrbital ωx j r.1) *
      (harmonicMehlerAxis ωy t a.2 r.2 * normalizedHermiteOrbital ωy 0 r.2) := by
    unfold planarOscillatorMehler planarOccupiedOrbital
    ring
  simp_rw [hfactor]
  refine ⟨hX.1.mul_prod hY.1, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun x => harmonicMehlerAxis ωx t a.1 x * normalizedHermiteOrbital ωx j x)
    (fun y => harmonicMehlerAxis ωy t a.2 y * normalizedHermiteOrbital ωy 0 y),
    hX.2, hY.2]
  simp only [Nat.cast_zero, zero_add, planarOccupiedEnergy, planarOccupiedOrbital]
  rw [show -t * (((j : ℝ) + 1 / 2) * ωx + ωy / 2) =
    -(t * (((j : ℝ) + 1 / 2) * ωx)) + -(t * (1 / 2 * ωy)) by ring, Real.exp_add]
  ring_nf

theorem kernel_mul_populationSlater {n : ℕ} (hn : 1 ≤ n)
    {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (a q : Fin n → ℝ × ℝ) :
    (∏ i, planarOscillatorMehler ωx ωy t (a i) (q i)) * populationSlater ωx ωy q =
      (Real.sqrt (n ! : ℝ))⁻¹ * (Matrix.of fun i j : Fin n =>
        planarOscillatorMehler ωx ωy t (a i) (q i) *
          planarOccupiedOrbital ωx ωy j (q i)).det := by
  let D := Matrix.diagonal (fun i => planarOscillatorMehler ωx ωy t (a i) (q i))
  let B := Matrix.of (fun i j : Fin n => planarOccupiedOrbital ωx ωy j (q i))
  have hmat : (Matrix.of fun i j : Fin n => planarOscillatorMehler ωx ωy t (a i) (q i) *
      planarOccupiedOrbital ωx ωy j (q i)) = D * B := by
    ext i j
    simp only [D, B, Matrix.diagonal_mul, Matrix.of_apply]
  rw [populationSlater, oscillatorSlater_eq_occupied_determinant hn hx hy, hmat, Matrix.det_mul]
  simp only [D, B, Matrix.det_diagonal, planarOccupiedOrbital]
  ring

/-- The unweighted one-population propagation is a scalar multiple of the original Slater factor. -/
theorem integral_populationSlater {n : ℕ} (hn : 1 ≤ n) {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : Fin n → ℝ × ℝ) :
    Integrable (fun q => (∏ i, planarOscillatorMehler ωx ωy t (a i) (q i)) *
      populationSlater ωx ωy q) ∧
    (∫ q, (∏ i, planarOscillatorMehler ωx ωy t (a i) (q i)) * populationSlater ωx ωy q) =
      (∏ j : Fin n, Real.exp (-t * planarOccupiedEnergy ωx ωy j)) *
        populationSlater ωx ωy a := by
  have hrow (i j : Fin n) :=
    planarMehler_occupiedOrbital hx hy ht (a i) (j : ℕ)
  simp_rw [kernel_mul_populationSlater hn hx hy]
  refine ⟨(integrable_rowDet _ fun i j => (hrow i j).1).const_mul _, ?_⟩
  rw [integral_const_mul]
  change (Real.sqrt (n ! : ℝ))⁻¹ * (∫ q : Fin n → ℝ × ℝ,
    (Matrix.of fun i j : Fin n => planarOscillatorMehler ωx ωy t (a i) (q i) *
      planarOccupiedOrbital ωx ωy j (q i)).det ∂(Measure.pi fun _ => volume)) = _
  rw [integral_rowDet _ fun i j => (hrow i j).1]
  simp_rw [(hrow _ _).2]
  let B := Matrix.of (fun i j : Fin n => planarOccupiedOrbital ωx ωy j (a i))
  let D := Matrix.diagonal (fun j : Fin n => Real.exp (-t * planarOccupiedEnergy ωx ωy j))
  have hmat : (Matrix.of fun i j : Fin n => Real.exp (-t * planarOccupiedEnergy ωx ωy j) *
      planarOccupiedOrbital ωx ωy j (a i)) = B * D := by
    ext i j
    simp only [B, D, Matrix.mul_diagonal, Matrix.of_apply]
    exact mul_comm _ _
  rw [hmat, Matrix.det_mul, populationSlater, oscillatorSlater_eq_occupied_determinant hn hx hy]
  simp only [D, B, Matrix.det_diagonal, planarOccupiedOrbital]
  ring

/-- An untouched population makes every within-population interaction insertion vanish
at its longitudinal seam, whenever the other factor is integrable. -/
theorem integral_samePopulationInsertion_zero {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : X → ℝ)
    (hn : 1 ≤ n) {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (a : Fin n → ℝ × ℝ) {p q : Fin n} (hpq : p ≠ q) (hwall : (a p).1 = (a q).1) :
    (∫ r : X × (Fin n → ℝ × ℝ), f r.1 * ((∏ i, planarOscillatorMehler ωx ωy t (a i) (r.2 i)) *
      populationSlater ωx ωy r.2) ∂(μ.prod volume)) = 0 := by
  have hSlater : populationSlater ωx ωy a = 0 := by
    unfold populationSlater oscillatorSlater
    have hrow : (Matrix.vandermonde (fun i => (a i).1)) p =
        (Matrix.vandermonde (fun i => (a i).1)) q := by
      funext j
      simp only [Matrix.vandermonde_apply, hwall]
    rw [Matrix.det_zero_of_row_eq hpq hrow, mul_zero, zero_mul]
  rw [integral_prod_mul f
    (fun q => (∏ i, planarOscillatorMehler ωx ωy t (a i) (q i)) *
      populationSlater ωx ωy q), (integral_populationSlater hn hx hy ht a).2,
    hSlater, mul_zero, mul_zero]

end

end C187.PassB
