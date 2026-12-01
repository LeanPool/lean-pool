/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep

/-! # Independent left and right effects on a marked occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In a coherent two-turn square around a surviving marked occurrence,
the two boundary effects add independently. Consequently the comparison and
equality produced by the left turn do not depend on the right turn's choice.
The common corner data are the proved coherent family data, not an assumed
identification of two different occurrences. -/
theorem rank_turn_family_length_rectangle {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) (E : ι → ι → Prop) (i j k : ι) (hij : i < j) (hjk : j < k)
    (d : ℕ) (core : List (Fin m × Bool))
    (words : Bool → Bool → FreeGroup (Fin m))
    (occ : Bool → Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Bool → Bool → FreeGroup (Fin m)) (left right : Bool → Bool → List (Fin m × Bool))
    (hbase : (occ false false).2.1 = left false false ++ core ++ right false false)
    (hleft : RankTurnOccurrenceTransportHypotheses m n r E i j d (words true false)
      (occ false false) (roots false false) core (left false false) (right false false)
      (occ true false) (roots true false) (left true false) (right true false))
    (hright : RankTurnOccurrenceTransportHypotheses m n r E k j d (words false true)
      (occ false false) (roots false false) core (left false false) (right false false)
      (occ false true) (roots false true) (left false true) (right false true))
    (hrightAfter : RankTurnOccurrenceTransportHypotheses m n r E k j d (words true true)
      (occ true false) (roots true false) core (left true false) (right true false)
      (occ true true) (roots true true) (left true true) (right true true))
    (hleftAfter : RankTurnOccurrenceTransportHypotheses m n r E i j d (words true true)
      (occ false true) (roots false true) core (left false true) (right false true)
      (occ true true) (roots true true) (left true true) (right true true)) :
    (occ false false).2.1.length + (occ true true).2.1.length =
        (occ true false).2.1.length + (occ false true).2.1.length ∧
      ((occ true false).2.1.length ≤ (occ false false).2.1.length ↔
        (occ true true).2.1.length ≤ (occ false true).2.1.length) ∧
      ((occ true false).2.1.length = (occ false false).2.1.length ↔
        (occ true true).2.1.length = (occ false true).2.1.length) := by
  have h00 := congrArg List.length hbase
  have h10 := congrArg List.length hleft.core_decomposition
  have h01 := congrArg List.length hright.core_decomposition
  have h11 := congrArg List.length hrightAfter.core_decomposition
  simp only [List.length_append] at h00 h10 h01 h11
  have hr10 := congrArg List.length (hleft.after_context hij).2
  have hl01 := congrArg List.length (hright.before_context hjk).2
  have hl11 := congrArg List.length (hrightAfter.before_context hjk).2
  have hr11 := congrArg List.length (hleftAfter.after_context hij).2
  have hrectangle : (occ false false).2.1.length + (occ true true).2.1.length =
      (occ true false).2.1.length + (occ false true).2.1.length := by omega
  exact ⟨hrectangle, by omega, by omega⟩

end BurnsideX.Proof
