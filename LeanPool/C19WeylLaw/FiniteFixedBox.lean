/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.SignedPeriodicMomentum

/-!
# Finite C19 eigenvalues at one fixed box length

The native spacing is `boxLength / L`. This module applies the already proved
C19 action-symbol remainder estimate to the *actual quantized Fourier labels*
of a periodic box. A band bound on physical momentum and the resolved-wave
condition are explicit. No continuum eigenvalue is inserted as a native law.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- Physical momentum readout of Mathlib's signed finite Fourier label, in
a box whose measured length is supplied as an explicit scale convention. -/
def physicalSignedMomentum (L : ℕ)
    (boxLength : ℝ) (label : PeriodicCubicMomentum L) : LatticeMomentum :=
  fun axis => 2 * Real.pi * ((label axis).valMinAbs : ℝ) / boxLength

/-- The predicted continuum spatial stiffness of the same signed integer
label. Its coefficient 12 is the C19 weighted second moment already proved
in Core, and the finite mode estimate below must approach this quantity. -/
def continuumBoxStiffness (L : ℕ)
    (boxLength : ℝ) (label : PeriodicCubicMomentum L) : ℝ :=
  12 * (2 * Real.pi / boxLength) ^ 2 *
    (((label 0).valMinAbs : ℝ) ^ 2 +
      ((label 1).valMinAbs : ℝ) ^ 2 +
      ((label 2).valMinAbs : ℝ) ^ 2)

/-- Core's action-derived quadratic symbol takes the standard box-mode
form after reading the finite signed label at the declared box length. -/
theorem physical_quadratic_is_box_stiffness (L : ℕ)
    (boxLength : ℝ) (label : PeriodicCubicMomentum L) :
    c19QuadraticSymbol (physicalSignedMomentum L boxLength label) =
      continuumBoxStiffness L boxLength label := by
  unfold c19QuadraticSymbol physicalSignedMomentum continuumBoxStiffness
  ring

/-- The native signed momentum of a quantized periodic mode is its physical
momentum times the box's lattice spacing. -/
theorem signed_periodic_as_scaled (L : ℕ) [NeZero L]
    (boxLength : ℝ) (label : PeriodicCubicMomentum L)
    (hbox : boxLength ≠ 0) :
    signedPeriodicMomentum L label =
      scaledMomentum (boxLength / L)
        (physicalSignedMomentum L boxLength label) := by
  funext axis
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  unfold signedPeriodicMomentum scaledMomentum physicalSignedMomentum
  field_simp [hL, hbox]

/-- At fixed box length the exact action-derived finite mode stiffness,
divided by spacing squared, approaches the derived C19 quadratic symbol.
The same finite label appears on both sides, with the full fourth-order
remainder bound retained. -/
theorem finite_fixed_box_symbol_error (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (boxLength radius : ℝ)
    (site : InfiniteCubicSite)
    (hbox : 0 < boxLength) (hradius : 0 ≤ radius)
    (hband : ∀ axis, |physicalSignedMomentum L boxLength label axis| ≤ radius)
    (hsmall : 2 * ((boxLength / L) * radius) ≤ 1) :
    |c19TransportSymbol (periodicQuantizedMomentum L label) /
        (boxLength / L) ^ 2 -
      c19QuadraticSymbol (physicalSignedMomentum L boxLength label)| ≤
        40 * (boxLength / L) ^ 2 * radius ^ 4 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hspacing : 0 < boxLength / L := div_pos hbox hL
  have h := fixed_scale_native_mode_energy
    (boxLength / L) radius (physicalSignedMomentum L boxLength label) site
    hspacing hradius hband hsmall
  rw [← signed_periodic_as_scaled L boxLength label (ne_of_gt hbox)] at h
  rw [native_mode_bond_energy_eq_symbol, finite_signed_symbol_eq] at h
  exact h

/-- Explicit finite-box comparison of the exact action spectrum with the
three-dimensional quadratic box spectrum, retaining the quantified error. -/
theorem finite_fixed_box_continuum_error (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L) (boxLength radius : ℝ)
    (site : InfiniteCubicSite)
    (hbox : 0 < boxLength) (hradius : 0 ≤ radius)
    (hband : ∀ axis, |physicalSignedMomentum L boxLength label axis| ≤ radius)
    (hsmall : 2 * ((boxLength / L) * radius) ≤ 1) :
    |c19TransportSymbol (periodicQuantizedMomentum L label) /
        (boxLength / L) ^ 2 -
      continuumBoxStiffness L boxLength label| ≤
        40 * (boxLength / L) ^ 2 * radius ^ 4 := by
  rw [← physical_quadratic_is_box_stiffness]
  exact finite_fixed_box_symbol_error L label boxLength radius site
    hbox hradius hband hsmall

end
end WeylC19
