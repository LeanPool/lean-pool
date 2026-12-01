/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.RepeatedContraction
public import LeanPool.BurnsideX.Proof.Powers.CyclicPowerOccurrence

/-! # A protected periodic contraction retains old cyclic canonicality -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Contract the same protected block in all fifteen actual copies of a
cyclic period. The new period's nonvanishing is explicit; its literal
canonical occurrence is constructed, rather than assumed from conjugacy. -/
theorem RankCoreHypotheses.cyclicallyCanonical_of_periodic_contraction {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n r triangles) (hr : 0 < r)
    (a D E : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ j ≤ r, relators n j))
    (hD : IsCyclicallyCanonical n r D)
    (P Q : List (Fin m × Bool)) (k t : ℕ) (hk : 15 ≤ k) (ht : 15 ≤ t)
    (hDword : D.toWord = P ++ (List.replicate k a.toWord).flatten ++ Q)
    (hEword : E.toWord = P ++ (List.replicate t a.toWord).flatten ++ Q)
    (hEnon : E ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r, relators n j)) :
    IsCyclicallyCanonical n r E := by
  obtain ⟨W, hW, L, R, hcut⟩ := ((isCyclicallyCanonical_pos_iff n r hr D).mp hD).2.1
  have hraw : L ++
      (List.replicate 15 (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R =
        W.toWord := by simpa only [hDword] using hcut
  have hcan : FreeGroup.mk (L ++
      (List.replicate 15 (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R) ∈
        canonicalWords n r := by rw [hraw, FreeGroup.mk_toWord]; exact hW
  have hred : FreeGroup.IsReduced (L ++
      (List.replicate 15 (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R) := by
    rw [hraw]
    exact FreeGroup.isReduced_toWord
  obtain ⟨hnew, hnewRed⟩ := h.replace_periodic_block_in_replicates
    a ha hnot P Q L R k t 15 hk ht hcan hred
  let V := FreeGroup.mk (L ++ (List.replicate 15 E.toWord).flatten ++ R)
  have hV : V.toWord = L ++ (List.replicate 15 E.toWord).flatten ++ R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (by
      simpa only [hEword] using hnewRed)]
  exact isCyclicallyCanonical_of_nonvanishing_power_occurrence E hEnon
    ⟨V, by simpa only [V, hEword] using hnew, ⟨L, R, hV.symm⟩⟩

end BurnsideX.Proof
