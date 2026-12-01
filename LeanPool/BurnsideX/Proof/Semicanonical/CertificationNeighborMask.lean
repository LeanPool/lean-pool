/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Reading a table at its two actual neighbour bits -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The displayed mask contains precisely the neighbours selected by the
row. Missing neighbours do not require choosing an artificial label. -/
theorem rank_certification_measure_at_neighbor_mask {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) (own : Bool) (p : Bool × Bool) :
    let T := Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true));
    ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j p.1 own p.2 := by
  classical
  dsimp only
  apply hTables.represents
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hij, _⟩ | ⟨hji, _⟩
    · exact Finset.mem_erase.mpr ⟨ne_of_lt hij.lt, Finset.mem_univ i⟩
    · exact Finset.mem_erase.mpr ⟨ne_of_gt hji.lt, Finset.mem_univ i⟩
  · intro i hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hp⟩ | ⟨hji, _⟩)
      · exact hp
      · exact False.elim (lt_asymm hij.lt hji.lt)
    · intro hp
      exact Or.inl ⟨hij, hp⟩
  · intro i hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hij, _⟩ | ⟨_, hp⟩)
      · exact False.elim (lt_asymm hij.lt hji.lt)
      · exact hp
    · intro hp
      exact Or.inr ⟨hji, hp⟩

end BurnsideX.Proof
