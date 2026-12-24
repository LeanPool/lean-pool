/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Height.Counts
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Weak height events as particle gaps

An observation below a threshold requires a minimum number of particles
at or to the right of its lattice observation.
-/

public section

namespace KPZDirectedLandscape.TASEP

theorem packed_height_le_iff {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) (y : Config (packedSites h ε).card) (j : Fin (packedSites h ε).card)
    (hj : (j.val : ℤ) + 1 = observationLabel h ε t x a) :
    packedHeight h ε t y x ≤ a ↔ latticeObservation h ε x ≤ y.val j := by
  classical
  rw [← packed_particle_prefix_card_ge_iff y (latticeObservation h ε x) j]
  let left := (Finset.univ.filter (fun i => y.val i < latticeObservation h ε x)).card
  let right := (Finset.univ.filter (fun i => latticeObservation h ε x ≤ y.val i)).card
  have hcount : (right : ℝ) + (left : ℝ) = ((packedSites h ε).card : ℝ) := by
    exact_mod_cast packed_particle_prefix_card_add_left y (latticeObservation h ε x)
  have hs := Real.sqrt_pos_of_pos ε.property
  have hlabel : j.val + 1 ≤ right ↔ observationLabel h ε t x a ≤ (right : ℤ) := by
    rw [← hj]
    norm_cast
  change packedHeight h ε t y x ≤ a ↔ j.val + 1 ≤ right
  rw [hlabel, observationLabel, Int.ceil_le]
  change Real.sqrt ε.val * ((packedHeightOffset h ε : ℝ) - latticeObservation h ε x +
    2 * (left : ℝ) + t.val / (ε.val * Real.sqrt ε.val)) ≤ a ↔ _
  rw [mul_comm (Real.sqrt ε.val), ← le_div_iff₀ hs, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  push_cast
  constructor <;> intro ha <;> linarith only [hcount, ha]

theorem packed_height_le_iff_lt_particle {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) (y : Config (packedSites h ε).card) (j : Fin (packedSites h ε).card)
    (hj : (j.val : ℤ) + 1 = observationLabel h ε t x a) :
    packedHeight h ε t y x ≤ a ↔ latticeObservation h ε x - 1 < y.val j := by
  rw [packed_height_le_iff h ε t x a y j hj]
  omega

end KPZDirectedLandscape.TASEP
