/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # Uniqueness of the marked occurrence data for a fixed turn output -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {ι : Type*} [LinearOrder ι] {m n r : ℕ} {E : ι → ι → Prop} {i j : ι} {d : ℕ}
  {B : FreeGroup (Fin m)}
  {oldOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {oldRoot : FreeGroup (Fin m)} {core oldLeft oldRight : List (Fin m × Bool)}

/-- A member to the left keeps a long aligned prefix, so its aligned root
is unchanged, even if its right end is shortened or prolonged. -/
theorem RankTurnOccurrenceTransportHypotheses.root_eq_of_before
    {y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {b : FreeGroup (Fin m)} {P Q : List (Fin m × Bool)}
    (h : RankTurnOccurrenceTransportHypotheses m n r E i j d B oldOcc oldRoot core oldLeft
        oldRight y b P Q)
    (hn : 16 ≤ n) (hr : 0 < r) (hji : j < i) (hrel : oldRoot ^ n ∈ relators n r)
    (hperiod : ∃ K : ℕ, oldOcc.2.1 <+: (List.replicate K oldRoot.toWord).flatten)
    (hdecomp : oldOcc.2.1 = oldLeft ++ core ++ oldRight)
    (hlen : oldRoot.toWord.length = d) (hlong : 16 * d ≤ core.length) : b = oldRoot := by
  obtain ⟨K, hpOld⟩ := hperiod
  obtain ⟨J, hpNew⟩ := h.fractional
  have hpreOld : oldLeft ++ core <+: oldOcc.2.1 := ⟨oldRight, hdecomp.symm⟩
  have hpreNew : oldLeft ++ core <+: y.2.1 := ⟨Q, by
    simpa only [(h.before_context hji).2] using h.core_decomposition.symm⟩
  exact (eq_of_aligned_rank_periods_long n r hn hr oldRoot b hrel h.relator (oldLeft ++ core) K J
    (hpreOld.trans hpOld) (hpreNew.trans hpNew) (by rw [hlen, List.length_append]; omega)).symm

end

end BurnsideX.Proof
