/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Particles at and to the right of a cutoff

Strict antitonicity of the positions makes the qualifying indices an initial
segment of the finite label order.
-/

public section

namespace KPZDirectedLandscape.TASEP

theorem packed_particle_prefix_card_add_left {N : ℕ} (y : Config N) (z : ℤ) :
    (Finset.univ.filter (fun i => z ≤ y.val i)).card +
      (Finset.univ.filter (fun i => y.val i < z)).card = N := by
  classical
  simpa only [not_le, Finset.card_univ, Fintype.card_fin] using
    (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not (fun i => z ≤ y.val i)

theorem packed_particle_prefix_card_ge_iff {N : ℕ} (y : Config N) (z : ℤ) (j : Fin N) :
    j.val + 1 ≤ (Finset.univ.filter (fun i => z ≤ y.val i)).card ↔ z ≤ y.val j := by
  classical
  constructor
  · intro hcard
    by_contra! hz
    have hsubset : Finset.univ.filter (fun i => z ≤ y.val i) ⊆ Finset.Iio j := by
      intro i hi
      have hzi := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hji =>
        (not_le_of_gt hz) (hzi.trans (y.property.antitone hji)))
    have hle := Finset.card_le_card hsubset
    rw [Fin.card_Iio] at hle
    omega
  · intro hz
    have hsubset : Finset.Iic j ⊆ Finset.univ.filter (fun i => z ≤ y.val i) := by
      intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hz.trans (y.property.antitone (Finset.mem_Iic.mp hi))⟩
    simpa only [Fin.card_Iic] using Finset.card_le_card hsubset

end KPZDirectedLandscape.TASEP
