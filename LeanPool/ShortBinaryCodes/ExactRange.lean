/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.FirstRank
public import LeanPool.ShortBinaryCodes.Family

/-!
# Sharp dimensions for the three allowed weights

The maximum only requires that every nonzero weight be allowed. The dimension spectrum
also requires projectivity and an occurrence of each of the three weights.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs

/-- The largest dimension, allowing zero and repeated columns and missing weights. -/
theorem maximum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1)) :
    IsGreatest {k | ∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C} (3 * u) := by
  obtain ⟨C, dim, hw, _⟩ := family u t n hu ht hn (3 * u) (by omega) le_rfl
  refine ⟨⟨C, dim, hw⟩, ?_⟩
  rintro k ⟨D, rfl, h⟩
  exact bound u t n hu ht hn D h

/-- Exactly the projective dimensions realizing all three weights. -/
theorem spectrum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1))
    (k : ℕ) :
    (∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C ∧
      distinct C ∧ allThree t n C) ↔ 2 * u < k ∧ k ≤ 3 * u := by
  constructor
  · rintro ⟨C, rfl, ok, d, h⟩
    exact ⟨first_rank u t n hu ht hn C ok d h, bound u t n hu ht hn C ok⟩
  rintro ⟨lo, hi⟩
  exact family u t n hu ht hn k lo hi

end LeanPool.ShortBinaryCodes.General.Pairs
