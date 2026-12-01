/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts

/-! # Prefix and suffix classes at one common actual canonical guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One actual new-period guard makes equal prefix classes literal even
when the two containing canonical words have DIFFERENT right contexts.
IH11 constructs the common-right-context canonical splice first. -/
theorem literal_prefix_eq_at_one_canonical_guard_of_class_eq {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n r triangles)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hnot : c ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (L R M S : List (Fin m × Bool))
    (hwordA : A.toWord = L ++ (List.replicate 15 c.toWord).flatten ++ R)
    (hwordB : B.toWord = M ++ (List.replicate 15 c.toWord).flatten ++ S)
    (hclass : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk L) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk M)) :
    L = M := by
  have hsource : FreeGroup.mk (L ++ (List.replicate 15 c.toWord).flatten ++ R) ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (L ++ (List.replicate 15 c.toWord).flatten ++
          R) := by
    rw [← hwordA, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  have htarget : FreeGroup.mk (M ++ (List.replicate 15 c.toWord).flatten ++ S) ∈
      canonicalWords n r ∧ FreeGroup.IsReduced (M ++ (List.replicate 15 c.toWord).flatten ++
          S) := by
    rw [← hwordB, FreeGroup.mk_toWord]
    exact ⟨hB, FreeGroup.isReduced_toWord⟩
  obtain ⟨hsplice, hred⟩ := canonicalWords_marker_splice hCore c hc hnot L R M S hsource htarget
  let C := FreeGroup.mk (L ++ (List.replicate 15 c.toWord).flatten ++ S)
  have hC : C ∈ canonicalWords n r := hsplice
  have hCword : C.toWord = L ++ (List.replicate 15 c.toWord).flatten ++ S := by
    change (FreeGroup.mk _).toWord = _
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hBgroup : B = FreeGroup.mk M * c ^ 15 * FreeGroup.mk S := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hwordB
  have hsame : C = B := by
    have hnormal := (hCore.classify C B).mpr (by
      rw [hBgroup]
      simp only [C, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord,
        map_mul, hclass])
    rwa [hCore.fixed C hC, hCore.fixed B hB] at hnormal
  have hword := hCword.symm.trans ((congrArg FreeGroup.toWord hsame).trans hwordB)
  exact List.append_cancel_right (List.append_cancel_right hword)

end BurnsideX.Proof
