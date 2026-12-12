/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.NormalizedCompetitionInterface
import Mathlib.Tactic

/-!
# Coordinates of the normalized competition interface

The second coordinate of the normalized interface equals one minus the first, up to a root-level
correction. This correction tends to zero, so convergence of the first coordinate determines the
vector limit. This supports Remark 4.4(1) of *Geodesics with a common direction in the planar
corner growth model*.
-/

@[expose] public section

open Filter LPPDifferentiability LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- For nonzero `n`, the normalized second coordinate is one minus the first coordinate plus a
root-level error. This routine identity supports convergence in Remark 4.4(1). -/
theorem normalizedCompetitionInterface_second_relation
    (ω : WeightEnvironment) (y : Lattice) (n : ℕ) (hn : n ≠ 0) :
    (normalizedCompetitionInterface ω y n).2 =
      1 - (normalizedCompetitionInterface ω y n).1 +
        ((antidiagonalLevel y + 1 : ℤ) : ℝ) / (n : ℝ) := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  dsimp [normalizedCompetitionInterface, competitionInterface]
  field_simp [hnReal]
  push_cast [antidiagonalLevel]
  ring

/-- First-coordinate convergence determines the normalized interface vector limit. The
root-level error vanishes, giving a routine convergence detail for Remark 4.4(1). -/
theorem normalizedCompetitionInterface_tendsto_of_fst
    (ω : WeightEnvironment) (y : Lattice) (r : ℝ)
    (hFirst : Tendsto
      (fun n => (normalizedCompetitionInterface ω y n).1) atTop (𝓝 r)) :
    Tendsto (normalizedCompetitionInterface ω y) atTop (𝓝 (r, 1 - r)) := by
  -- The root-level correction tends to zero after division by `n`.
  have hErrorEq : ∀ᶠ n : ℕ in atTop,
      ((antidiagonalLevel y + 1 : ℤ) : ℝ) / (n : ℝ) =
        (normalizedCompetitionInterface ω y n).2 -
          (1 - (normalizedCompetitionInterface ω y n).1) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : n ≠ 0 := by omega
    rw [normalizedCompetitionInterface_second_relation ω y n hn0]
    ring
  have hError : Tendsto
      (fun n => (normalizedCompetitionInterface ω y n).2 -
        (1 - (normalizedCompetitionInterface ω y n).1)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat
      (((antidiagonalLevel y + 1 : ℤ) : ℝ))).congr' hErrorEq
  -- Add the vanishing error to the limit of one minus the first coordinate.
  have hOneMinus : Tendsto
      (fun n => 1 - (normalizedCompetitionInterface ω y n).1) atTop
      (𝓝 (1 - r)) := tendsto_const_nhds.sub hFirst
  have hSecond : Tendsto
      (fun n => (normalizedCompetitionInterface ω y n).2) atTop
      (𝓝 (1 - r)) := by
    have hSum := hError.add hOneMinus
    have hIdentity : (fun n => (normalizedCompetitionInterface ω y n).2) =
        fun n => ((normalizedCompetitionInterface ω y n).2 -
          (1 - (normalizedCompetitionInterface ω y n).1)) +
            (1 - (normalizedCompetitionInterface ω y n).1) := by
      funext n
      ring
    rw [hIdentity]
    simpa only [zero_add] using hSum
  exact hFirst.prodMk_nhds hSecond

end LPP.NoThreeGeodesics
