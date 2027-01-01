/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FiniteModeCount
public import LeanPool.C19WeylLaw.LowEnergyExclusion
public import LeanPool.LatticeDiracDerivation.BrillouinZoneAudit

/-!
# The finite periodic C19 zero has one Fourier label

The principal-chart result alone does not establish a statement about
quantized labels, because the provider represents them in `[0, 2π)`. We use
the finite character and the action-derived positive bond sum instead. This
avoids assuming a continuum momentum chart or a cutoff exclusion theorem.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- The positive face step from the origin is exactly one periodic lattice
unit in the selected axis. -/
theorem positive_face_is_axis_unit (L : ℕ) (axis : Fin 3) :
    periodicC19Neighbor L (0 : PeriodicCubicSite L) (positiveFace axis) =
      periodicCubicAxisUnit L axis := by
  funext component
  fin_cases axis <;> fin_cases component <;>
    simp [periodicC19Neighbor, periodicCubicAxisUnit, positiveFace, c19Coord]

/-- A zero of the exact finite C19 symbol is the zero character label.
The positive face bonds alone separate all three cyclic coordinates. -/
theorem finite_symbol_zero_label (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L)
    (hzero : c19TransportSymbol (periodicQuantizedMomentum L label) = 0) :
    label = 0 := by
  funext axis
  have hface := c19_zero_forces_every_bond_character
    (periodicQuantizedMomentum L label) hzero (positiveFace axis)
  have hstep := periodic_quantized_character_neighbor L label
    (0 : PeriodicCubicSite L) (positiveFace axis)
  rw [positive_face_is_axis_unit] at hstep
  have horigin : periodicQuantizedCharacter L label
      (0 : PeriodicCubicSite L) = 1 := by
    simp [periodicQuantizedCharacter]
  rw [horigin, one_mul, hface] at hstep
  have haxis := periodic_quantized_add_char_axis_unit L label axis
  change periodicQuantizedCharacter L label (periodicCubicAxisUnit L axis) =
    ZMod.stdAddChar (label axis) at haxis
  have hstd : ZMod.stdAddChar (label axis) = 1 := haxis.symm.trans hstep
  apply ZMod.injective_stdAddChar
  simpa using hstd

/-- The zero periodic label has zero exact native stiffness. -/
theorem finite_zero_label_symbol (L : ℕ) :
    c19TransportSymbol
      (periodicQuantizedMomentum L (0 : PeriodicCubicMomentum L)) = 0 := by
  have hmomentum :
      periodicQuantizedMomentum L (0 : PeriodicCubicMomentum L) =
        (fun _ => 0) := by
    funext axis
    simp [periodicQuantizedMomentum]
  rw [hmomentum]
  exact c19_transport_symbol_zero

/-- The finite action-derived gap has exactly one scalar Fourier zero.
The count is by distinct characters, even when other eigenvalues are
degenerate. -/
theorem finite_zero_gap_count (L : ℕ) [NeZero L] :
    finiteSpectralCount L 0 = 1 := by
  have hpredicate (label : PeriodicCubicMomentum L) :
      c19TransportSymbol (periodicQuantizedMomentum L label) ≤ 0 ↔
        label = 0 := by
    constructor
    · intro h
      exact finite_symbol_zero_label L label
        (le_antisymm h (c19_transport_symbol_nonnegative _))
    · intro h
      subst label
      exact le_of_eq (finite_zero_label_symbol L)
  have hfilter :
      (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
        c19TransportSymbol (periodicQuantizedMomentum L label) ≤ 0) =
          {0} := by
    ext label
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact hpredicate label
  unfold finiteSpectralCount
  rw [hfilter]
  simp

end
end WeylC19
