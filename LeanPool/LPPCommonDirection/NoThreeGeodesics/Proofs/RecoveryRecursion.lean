/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.AntidiagonalLevel
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.StepVector
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveryRecursionLocal
import Mathlib.Tactic

/-!
# Backward determination of recovering cocycles

Recovery and additivity give a recursion for the diagonal increments. Agreement on outgoing
edges above one level then determines the entire cocycle, as in Lemma 7.1 of *Geodesics with a
common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Recovery gives the diagonal recursion and determines the whole cocycle from its edges above any
cutoff (Lemma 7.1(a)–(b)).
-/
theorem Proof.recovering_cocycle_recursion
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) :
    (∀ x : Lattice,
      B.val (x + e₁) (x + e₂) =
        ω (x + e₁) - ω (x + e₂) +
          max (B.val (x + e₁ + e₁) (x + e₁ + e₂)) 0 -
          max (-B.val (x + e₁ + e₂) (x + e₂ + e₂)) 0) ∧
    (∀ (B' : RecoveringCocycle ω) (m : ℤ),
      (∀ y : Lattice, m ≤ antidiagonalLevel y →
        ∀ east : Bool,
          B.val y (y + stepVector east) = B'.val y (y + stepVector east)) →
      B = B') := by
  constructor
  · intro x
    exact recovering_cocycle_diagonal_recursion ω B x
  · intro B' m hAgreement
    -- Start with agreement above the cutoff and descend one level at a time.
    have hDown : ∀ n : ℕ, ∀ y : Lattice,
        m - (n : ℤ) ≤ antidiagonalLevel y →
        ∀ east : Bool,
          B.val y (y + stepVector east) = B'.val y (y + stepVector east) := by
      intro n
      induction n with
      | zero =>
          intro y hy east
          exact hAgreement y (by simpa using hy) east
      | succ n ih =>
          intro y hy east
          by_cases hyHigh : m - (n : ℤ) ≤ antidiagonalLevel y
          · exact ih y (by omega) east
          · have hyLevel : antidiagonalLevel y = m - (n : ℤ) - 1 := by omega
            have hLevelEast :
                antidiagonalLevel (y + e₁) = antidiagonalLevel y + 1 := by
              simp [antidiagonalLevel, latticeEast]
              ring
            have hLevelNorth :
                antidiagonalLevel (y + e₂) = antidiagonalLevel y + 1 := by
              simp [antidiagonalLevel, latticeNorth]
              ring
            have hNorth :
                B.val (y + e₁) (y + e₁ + e₂) =
                  B'.val (y + e₁) (y + e₁ + e₂) := by
              have h := ih (y + e₁) (by rw [hLevelEast, hyLevel]; omega) false
              simpa [stepVector, latticeNorth] using h
            have hEast :
                B.val (y + e₂) (y + e₁ + e₂) =
                  B'.val (y + e₂) (y + e₁ + e₂) := by
              have h := ih (y + e₂) (by rw [hLevelNorth, hyLevel]; omega) true
              have hSwitch : (y + e₂) + e₁ = y + e₁ + e₂ := by
                ext <;> simp [latticeEast, latticeNorth, add_comm, add_left_comm, add_assoc]
              simpa [stepVector, latticeEast, hSwitch] using h
            -- Additivity determines the diagonal increment from those two future edges.
            have hAdd := B.property.1 (y + e₁) (y + e₂) (y + e₁ + e₂)
            have hAdd' := B'.property.1 (y + e₁) (y + e₂) (y + e₁ + e₂)
            have hDiagonal :
                B.val (y + e₁) (y + e₂) = B'.val (y + e₁) (y + e₂) := by
              linarith only [hAdd, hAdd', hNorth, hEast]
            -- The two positive-part identities recover both outgoing edge types.
            have hOutgoing := recovering_cocycle_outgoing_positive_parts ω B y
            have hOutgoing' := recovering_cocycle_outgoing_positive_parts ω B' y
            have hEastOut : B.val y (y + e₁) = B'.val y (y + e₁) := by
              rw [hOutgoing.1, hOutgoing'.1, hDiagonal]
            have hNorthOut : B.val y (y + e₂) = B'.val y (y + e₂) := by
              rw [hOutgoing.2, hOutgoing'.2, hDiagonal]
            cases east with
            | false => simpa [stepVector] using hNorthOut
            | true => simpa [stepVector] using hEastOut
    -- For any fixed vertex, a natural distance below the cutoff reaches its level.
    have hAllEdges : ∀ y : Lattice, ∀ east : Bool,
        B.val y (y + stepVector east) = B'.val y (y + stepVector east) := by
      intro y east
      by_cases hy : m ≤ antidiagonalLevel y
      · exact hAgreement y hy east
      · have hDistanceNonneg : 0 ≤ m - antidiagonalLevel y := by omega
        let n : ℕ := (m - antidiagonalLevel y).toNat
        have hn : (n : ℤ) = m - antidiagonalLevel y := by
          dsimp [n]
          exact Int.toNat_of_nonneg hDistanceNonneg
        exact hDown n y (by omega) east
    -- Edge determination now identifies the entire additive fields.
    exact Subtype.ext (additiveField_eq_of_edges_eq B.val B'.val B.property.1 B'.property.1
        hAllEdges)

end LPP.NoThreeGeodesics
