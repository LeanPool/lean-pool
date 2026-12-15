/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ConditionalSectorKernel

/-!
DRE20/BR12 section 4, using the retained DRE16 full-spin primitive conditional
sampler contract separately in the two control sectors. This does not prove
the DRE16 Ising sampler or its all-mode Majorana/Vandermonde argument.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113
namespace ConditionalSectors

variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Scalar observables are fixed for any finite GKSL Heisenberg generator. -/
lemma scalar_fixed (B : BulkOp) (L : Unit → BulkOp) (z : ℂ) :
    generatorAdjoint B L (z • (1 : BulkOp)) = 0 := by
  rw [generatorAdjoint_eq_hamiltonian_of_commutes B L (z • (1 : BulkOp))
    (by intro a; simp) (by intro a; simp)]
  simp

/-- The actual base generator has exactly the two control-sector scalars, assuming
only the two DRE16 conditional primitive fixed-observable conclusions. The
faithful full stationary state and normalized CAR are checked separately. -/
theorem fixed_base_iff_two_sector_scalars {BPlus BMinus : BulkOp}
    (hBPlus : BPlus.IsHermitian) (hBMinus : BMinus.IsHermitian)
    (lPlus lMinus : BulkOp) {ρ : SpinOp} (hρ : ρ.PosDef)
    (hstat : generator (sectorDiagonal BPlus BMinus)
      (conditionalJumps lPlus lMinus) ρ = 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp))
    (hI16Plus : ∀ A : BulkOp,
      generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) A = 0 →
        ∃ z : ℂ, A = z • (1 : BulkOp))
    (hI16Minus : ∀ D : BulkOp,
      generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) D = 0 →
        ∃ z : ℂ, D = z • (1 : BulkOp))
    (X : SpinOp) :
    generatorAdjoint (sectorDiagonal BPlus BMinus)
        (conditionalJumps lPlus lMinus) X = 0 ↔
      ∃ zPlus zMinus : ℂ,
        X = sectorDiagonal (zPlus • (1 : BulkOp)) (zMinus • (1 : BulkOp)) := by
  rw [fixed_conditional_iff_diagonal_fixed hBPlus hBMinus lPlus lMinus
    hρ hstat hCAR X]
  constructor
  · rintro ⟨A, D, hX, hA, hD⟩
    obtain ⟨zPlus, rfl⟩ := hI16Plus A hA
    obtain ⟨zMinus, rfl⟩ := hI16Minus D hD
    exact ⟨zPlus, zMinus, hX⟩
  · rintro ⟨zPlus, zMinus, hX⟩
    exact ⟨_, _, hX, scalar_fixed BPlus _ zPlus, scalar_fixed BMinus _ zMinus⟩


end ConditionalSectors
end C113
