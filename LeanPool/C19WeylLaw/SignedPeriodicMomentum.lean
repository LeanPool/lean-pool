/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.PeriodicSymbol
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Principal momentum coordinates for finite periodic Fourier labels

Mathlib's `ZMod.valMinAbs` selects a signed integer representative of each
cyclic label. The bound here is uniform in the torus size and puts every
coordinate in the principal Brillouin chart. Equality of its native C19
symbol to the nonnegative-residue chart is a separate required theorem.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- The signed real momentum chart of a finite periodic Fourier label. -/
def signedPeriodicMomentum (L : ℕ)
    (label : PeriodicCubicMomentum L) : LatticeMomentum :=
  fun axis => 2 * Real.pi * ((label axis).valMinAbs : ℝ) / L


/-- Every signed representative lies in the principal momentum chart,
including the possible Nyquist boundary. -/
theorem signed_periodic_principal (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (axis : Fin 3) :
    |signedPeriodicMomentum L label axis| ≤ Real.pi := by
  have hbounds := (label axis).valMinAbs_mem_Ioc
  have hlo : -(L : ℝ) ≤ ((label axis).valMinAbs : ℝ) * 2 := by
    exact_mod_cast hbounds.1.le
  have hhi : ((label axis).valMinAbs : ℝ) * 2 ≤ (L : ℝ) := by
    exact_mod_cast hbounds.2
  have habs : |((label axis).valMinAbs : ℝ)| ≤ (L : ℝ) / 2 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have htwoPi : 0 < 2 * Real.pi := by positivity
  unfold signedPeriodicMomentum
  rw [abs_div, abs_mul, abs_of_pos htwoPi, abs_of_pos hL]
  apply (div_le_iff₀ hL).mpr
  calc
    2 * Real.pi * |((label axis).valMinAbs : ℝ)| ≤
        2 * Real.pi * ((L : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left habs htwoPi.le
    _ = Real.pi * L := by ring

/-- The reciprocal-lattice turn that changes the usual residue chart into
Mathlib's signed representative, independently in each cube axis. -/
def signedRepresentativeTurns (L : ℕ)
    (label : PeriodicCubicMomentum L) : Fin 3 → ℤ :=
  fun axis => if (label axis).val ≤ L / 2 then 0 else -1

/-- Signed and nonnegative charts of the same periodic Fourier label differ
only by integral reciprocal-lattice turns. -/
theorem signed_momentum_is_reciprocal_shift (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) :
    signedPeriodicMomentum L label =
      reciprocalShift (periodicQuantizedMomentum L label)
        (signedRepresentativeTurns L label) := by
  funext axis
  change 2 * Real.pi * ((label axis).valMinAbs : ℝ) / L =
    2 * Real.pi * ((label axis).val : ℝ) / L +
      ((if (label axis).val ≤ L / 2 then 0 else -1 : ℤ) : ℝ) *
        (2 * Real.pi)
  rw [ZMod.valMinAbs_def_pos]
  by_cases h : (label axis).val ≤ L / 2
  · simp [h]
  · have hL : (L : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne L)
    simp [h]
    field_simp
    ring

/-- Each finite Fourier label has the same exact C19 stiffness in its signed
principal chart and its original nonnegative residue chart. -/
theorem finite_signed_symbol_eq (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) :
    c19TransportSymbol (signedPeriodicMomentum L label) =
      c19TransportSymbol (periodicQuantizedMomentum L label) := by
  rw [signed_momentum_is_reciprocal_shift]
  exact c19_symbol_reciprocal_periodic _ _

/-- An action-derived low-stiffness finite Fourier label must lie near zero
in each signed momentum coordinate. This rules out a distant Brillouin-zone
mode imitating a fixed low-frequency mode. -/
theorem finite_low_energy_signed_axis (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (axis : Fin 3)
    (threshold : ℝ)
    (henergy : c19TransportSymbol (periodicQuantizedMomentum L label) ≤
      threshold) :
    8 / Real.pi ^ 2 * (signedPeriodicMomentum L label axis) ^ 2 ≤
      threshold := by
  apply low_energy_principal_axis (signedPeriodicMomentum L label) axis
    threshold (signed_periodic_principal L label axis)
  rwa [finite_signed_symbol_eq]

/-- At a fixed box length and fixed scaled-stiffness threshold, every
low-energy signed integer label is bounded independently of the number of
lattice sites. This is the uniform finite-torus exclusion required before
comparing the native and continuum counts. -/
theorem finite_fixed_box_integer_bound (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (axis : Fin 3)
    (boxLength threshold : ℝ)
    (henergy : c19TransportSymbol (periodicQuantizedMomentum L label) ≤
      (boxLength / L) ^ 2 * threshold) :
    32 * (((label axis).valMinAbs : ℝ) ^ 2) ≤
      boxLength ^ 2 * threshold := by
  have h := finite_low_energy_signed_axis L label axis
    ((boxLength / L) ^ 2 * threshold) henergy
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hleft :
      8 / Real.pi ^ 2 * (signedPeriodicMomentum L label axis) ^ 2 =
        32 * (((label axis).valMinAbs : ℝ) ^ 2) / (L : ℝ) ^ 2 := by
    unfold signedPeriodicMomentum
    field_simp [hpi, hL]
    ring
  have hright :
      (boxLength / L) ^ 2 * threshold =
        boxLength ^ 2 * threshold / (L : ℝ) ^ 2 := by
    field_simp [hL]
  rw [hleft, hright] at h
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hLpos)).mp h

end
end WeylC19
