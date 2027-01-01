/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FiniteZeroMode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact periodicity of the action-derived C19 symbol

The finite Fourier labels use nonnegative residue representatives. A
low-energy estimate needs signed representatives in the principal chart.
This theorem proves the exact symbol is unchanged by integer reciprocal-
lattice shifts, before any representative is changed. The later finite-label
principalization and uniform count remain separate obligations.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- Shift each lattice momentum coordinate by an integer multiple of a full
reciprocal period. -/
def reciprocalShift (momentum : LatticeMomentum) (turns : Fin 3 → ℤ) :
    LatticeMomentum :=
  fun axis => momentum axis + (turns axis : ℝ) * (2 * Real.pi)

/-- Each C19 bond phase changes by an integral number of full turns. -/
theorem reciprocal_shift_phase (momentum : LatticeMomentum)
    (turns : Fin 3 → ℤ) (direction : C19Neighbor) :
    c19PhaseAngle (reciprocalShift momentum turns) direction =
      c19PhaseAngle momentum direction +
        ((∑ axis : Fin 3, turns axis * c19Coord axis direction : ℤ) : ℝ) *
          (2 * Real.pi) := by
  unfold c19PhaseAngle reciprocalShift
  push_cast
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro axis _
  ring

/-- Integer reciprocal-lattice shifts leave the exact face-and-edge C19
transport symbol invariant. This is an exact lattice identity, not a
long-wave approximation. -/
theorem c19_symbol_reciprocal_periodic (momentum : LatticeMomentum)
    (turns : Fin 3 → ℤ) :
    c19TransportSymbol (reciprocalShift momentum turns) =
      c19TransportSymbol momentum := by
  unfold c19TransportSymbol
  apply Finset.sum_congr rfl
  intro direction _
  simp only [c19Character, normSq_one_sub_exp_I,
    reciprocal_shift_phase, Real.cos_add_int_mul_two_pi]

end
end WeylC19
