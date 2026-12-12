/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.VacuumSpectrum
public import LeanPool.C19FreeWaveLorentz.CenteredMode
public import LeanPool.C19FieldSectors.Stage2.CorkscrewMaxwell

/-! # The registered light and matter branches in the full vacuum spectrum -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open BigOperators

/-- The lattice wave vector along the third Cartesian axis. -/
def axialMomentum (k : ℝ) : LeanDirac.LatticeMomentum := ![0, 0, k]

theorem axial_transport_symbol (k : ℝ) :
    LeanDirac.c19TransportSymbol (axialMomentum k) = 24 * (1 - Real.cos k) := by
  simp only [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
    LeanDirac.normSq_one_sub_exp_I]
  norm_num [LeanDirac.c19Weight, LeanDirac.c19PhaseAngle, LeanDirac.c19Coord,
    axialMomentum, Fin.sum_univ_succ, Real.cos_neg]
  ring

/-- The phase of the existing C19FieldSectors axial Maxwell launch is on
the massless χ branch of the unrestricted centered dispersion. -/
theorem maxwell_phase_is_chi_branch (k : ℝ) :
    2 * (1 - Real.cos (LeanEinstein.Stage2.CorkscrewMaxwell.phaseAdvance k)) =
      LeanEinstein.ApprovedLight.step ^ 2 * (vacuumSquaredFrequencies (axialMomentum k)).2.2 := by
  rw [vacuumSquaredFrequencies]
  change _ = _ * LeanDirac.c19TransportSymbol (axialMomentum k)
  rw [axial_transport_symbol, LeanEinstein.Stage2.CorkscrewMaxwell.native_dispersion]
  ring

/-- The transverse Ψ frequency is the modal frequency of the pinned free
Dirac derivation. The mass coefficient shares the actual action's χ₀. -/
theorem dirac_frequency_is_transverse_branch (k : LeanDirac.LatticeMomentum) :
    (vacuumSquaredFrequencies k).2.1 =
      LeanDirac.uniformVacuumModalSquare LeanDirac.chi0 k := rfl

/-- A uniform real-axis vacuum field with the canonical amplitude. -/
def canonicalVacuumAxis : C3 := ![0, 0, 19]

theorem canonical_vacuum_axis_density : density canonicalVacuumAxis = chi0 ^ 2 := by
  norm_num [density, canonicalVacuumAxis, Fin.sum_univ_three, Complex.normSq, chi0]

/-- A nonzero direction for each branch. These directions are admitted by
the native action without any projection of the time update. -/
theorem nonzero_polarization_witnesses :
    ∃ p b d : C3,
      density p = chi0 ^ 2 ∧ wedge canonicalVacuumAxis p = 0 ∧
      density b = 1 ∧ (∑ j, star (canonicalVacuumAxis j) * b j) = 0 ∧
      density d = 1 := by
  refine ⟨canonicalVacuumAxis, ![1, 0, 0], ![0, 1, 0],
    canonical_vacuum_axis_density, wedge_self _, ?_, ?_, ?_⟩ <;>
    norm_num [density, canonicalVacuumAxis, Fin.sum_univ_three, Complex.normSq]

end
end LeanLorentz
