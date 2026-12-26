/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Basic
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LocalDefectPath
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cocycle bounds for finite path weights

Recovery bounds each finite path weight by the cocycle increment between its endpoints. Equality
holds exactly when every edge is calibrated; the same criterion applies to last-passage times.
This supports the calibration identities in Section 2.2 of *Geodesics with a common direction in
the planar corner growth model*.
-/

public section

open LPPDifferentiability LPP.Busemann
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/-- Recovery bounds a finite path's weight by its cocycle increment; equality means that every
edge is calibrated (`eq:calibration`). -/
theorem pathWeight_le_and_eq_iff_calibrated
    (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (x : Lattice) (d : ℕ × ℕ) (p : LPPDifferentiability.Path x d) :
    pathWeight ω p ≤ B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) ∧
      (pathWeight ω p = B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) ↔
        ∀ i : Fin (d.1 + d.2),
          B.val (p.vertex i.castSucc) (p.vertex i.succ) =
            ω (p.vertex i.castSucc)) := by
  -- Recovery bounds each collected weight by the increment on the chosen edge.
  have hEdge (i : Fin (d.1 + d.2)) :
      ω (p.vertex i.castSucc) ≤ B.val (p.vertex i.castSucc) (p.vertex i.succ) := by
    rw [← B.property.2 (p.vertex i.castSucc)]
    rcases p.step i with hEast | hNorth
    · rw [hEast]
      exact min_le_left _ _
    · rw [hNorth]
      exact min_le_right _ _
  -- Additivity telescopes the finite sum, including the empty path.
  have hTelescope :
      (∑ i : Fin (d.1 + d.2), B.val (p.vertex i.castSucc) (p.vertex i.succ)) =
        B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) := by
    rw [LPP.finite_edge_potential_telescope (d.1 + d.2) B.val B.property.1 p.vertex,
      p.start, p.finish]
  have hBound : pathWeight ω p ≤ B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) := by
    rw [← hTelescope]
    exact Finset.sum_le_sum fun i _ => hEdge i
  refine ⟨hBound, ?_⟩
  -- Equality of the sums forces every nonnegative edge defect to vanish.
  constructor
  · intro hWeight
    have hDefectSum :
        (∑ i : Fin (d.1 + d.2),
          (B.val (p.vertex i.castSucc) (p.vertex i.succ) -
            ω (p.vertex i.castSucc))) = 0 := by
      rw [Finset.sum_sub_distrib, hTelescope]
      change B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) - pathWeight ω p = 0
      rw [hWeight, sub_self]
    have hZero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (hEdge i))).mp hDefectSum
    intro i
    exact sub_eq_zero.mp (hZero i (Finset.mem_univ i))
  · intro hCal
    rw [← hTelescope]
    exact Finset.sum_congr rfl fun i _ => (hCal i).symm

/-- Passage is bounded by the cocycle, with equality exactly when some path between the same
endpoints is calibrated (`eq:calibration`). -/
theorem lastPassage_le_and_eq_iff_calibrated
    (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (x : Lattice) (d : ℕ × ℕ) :
    lastPassage ω x d ≤ B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) ∧
      (lastPassage ω x d = B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) ↔
        ∃ p : LPPDifferentiability.Path x d,
          ∀ i : Fin (d.1 + d.2),
            B.val (p.vertex i.castSucc) (p.vertex i.succ) =
              ω (p.vertex i.castSucc)) := by
  -- Apply the finite weight bound to a maximizing path.
  obtain ⟨p, hp⟩ := exists_pathWeight_eq_lastPassage ω x d
  have hPath := pathWeight_le_and_eq_iff_calibrated ω B x d p
  have hBound : lastPassage ω x d ≤ B.val x (x + ((d.1 : ℤ), (d.2 : ℤ))) := by
    rw [← hp]
    exact hPath.1
  refine ⟨hBound, ?_⟩
  constructor
  · intro hPassage
    exact ⟨p, hPath.2.mp (hp.trans hPassage)⟩
  · rintro ⟨q, hCal⟩
    -- A calibrated path attains the bound, so passage attains it as well.
    have hWeight := (pathWeight_le_and_eq_iff_calibrated ω B x d q).2.mpr hCal
    exact le_antisymm hBound (hWeight ▸ pathWeight_le_lastPassage ω q)

end LPP.NoThreeGeodesics
