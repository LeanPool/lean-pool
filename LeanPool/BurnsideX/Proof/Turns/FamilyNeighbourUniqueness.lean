/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

/-! # At most one active interaction edge on each side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {ι : Type*} [LinearOrder ι] {m n r : ℕ} {E : ι → ι → Prop} [DecidableRel E]
  {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
  {coreRoots : ι → FreeGroup (Fin m)} {A : FreeGroup (Fin m)}
  {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
  (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)

include h

theorem RankTurnFamilyHypotheses.eq_of_left_neighbours {a b j : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hj : j ∈ S) (haj : E a j) (hbj : E b j)
    (hajOrder : a < j) (hbjOrder : b < j) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim (h.adjacent a ha j hj haj b hb hab hbjOrder)
  · exact hab
  · exact False.elim (h.adjacent b hb j hj hbj a ha hba hajOrder)

theorem RankTurnFamilyHypotheses.eq_of_right_neighbours {a b j : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hj : j ∈ S) (haj : E a j) (hbj : E b j)
    (hja : j < a) (hjb : j < b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim (h.adjacent j hj b hb (h.symmetric b j hbj) a ha hja hab)
  · exact hab
  · exact False.elim (h.adjacent j hj a ha (h.symmetric a j haj) b hb hjb hba)

end

end BurnsideX.Proof
