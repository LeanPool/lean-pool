/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PeriodCuts
public import LeanPool.BurnsideX.ART.Word.EqualLengthAlignedPeriods
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # Conjugated relators at two actual overlapping equal-period cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A whole period of actual overlap identifies the conjugated powers
when the period lengths are already known equal. Both roots are rotated at
the SAME intersection cut before their literal words are compared. -/
theorem conjugated_relators_eq_of_equal_period_overlap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (L u R P z T : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ R) (htrace : A.toWord = P ++ z ++ T)
    (b a : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) (ha : a ^ n ∈ relators n s)
    (J K : ℕ) (hu : u <+: (List.replicate J b.toWord).flatten)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (hlen : b.toWord.length = a.toWord.length)
    (hoverlap : a.toWord.length ≤
      min (L.length + u.length) (P.length + z.length) - max L.length P.length) :
    FreeGroup.mk L * b ^ n * (FreeGroup.mk L)⁻¹ =
      FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹ := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => (root_properties_of_pow_mem_relators n s (by omega) hs a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  obtain ⟨x, y, w, hparts, _, hxpos, hypos⟩ :=
    exists_positioned_middle_intersection A.toWord L u R P z T hword htrace
      (by omega) (by omega)
  have hcommon : A.toWord = (L ++ x) ++ y ++ (w ++ R) := by
    rw [hword, hparts]
    simp only [List.append_assoc]
  obtain ⟨q, t, hleft, _, hsplit⟩ := exists_pieces_of_literal_interval_containment
    A.toWord (L ++ x) y (w ++ R) P z T hcommon htrace
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have hprefixB : x ++ y <+: (List.replicate J b.toWord).flatten :=
    (show x ++ y <+: u from ⟨w, hparts.symm⟩).trans hu
  have hprefixA : q ++ y <+: (List.replicate K a.toWord).flatten :=
    (show q ++ y <+: z from ⟨t, hsplit.symm⟩).trans hz
  obtain ⟨c, _, hclen, hyc, hconjB⟩ :=
    exists_rank_period_at_cut m n hm hn hbound s hs hprev b hb x y J hprefixB
  obtain ⟨d, _, hdlen, hyd, hconjA⟩ :=
    exists_rank_period_at_cut m n hm hn hbound s hs hprev a ha q y K hprefixA
  have hcd : c = d := FreeGroup.toWord_injective
    (eq_of_equal_length_periodic_prefixes c.toWord d.toWord y J K hyc hyd
      (hclen.trans (hlen.trans hdlen.symm)) (by rw [hclen, hlen]; omega))
  have hcut : FreeGroup.mk (L ++ x) = FreeGroup.mk P * FreeGroup.mk q := by
    rw [hleft, ← FreeGroup.mul_mk]
  calc
    _ = FreeGroup.mk (L ++ x) * c ^ n * (FreeGroup.mk (L ++ x))⁻¹ := by
      rw [← FreeGroup.mul_mk, ← hconjB n]
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    _ = FreeGroup.mk (L ++ x) * d ^ n * (FreeGroup.mk (L ++ x))⁻¹ := by rw [hcd]
    _ = _ := by
      rw [hcut, ← hconjA n]
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end BurnsideX.Proof
