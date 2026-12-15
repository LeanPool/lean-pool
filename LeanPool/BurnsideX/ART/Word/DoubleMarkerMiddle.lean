/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PowerRemainder
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals

/-! # Three double markers leave two full periods between free caps -/

@[expose] public section

namespace ART

/-- If both outside caps exclude one marker, a span through three double
markers leaves the two full periods between their half-marker cuts inside
the middle. Both copies and the middle keep their actual positions. -/
theorem exists_two_periods_in_middle_of_three_double_markers {α : Type*}
    (block marker H F D z E : List α) (hblock : block = marker ++ marker ++ H)
    (hF : F = D ++ z ++ E) (hD : ¬marker <:+: D) (hE : ¬marker <:+: E)
    (hspan : ((List.replicate 2 block).flatten ++ marker ++ marker) <:+: F) :
    ∃ v : List α, v <:+: (List.replicate 3 block).flatten ∧ v <:+: z ∧
      v.length = 2 * block.length := by
  obtain ⟨X, Y, hXY⟩ := hspan
  let S := (List.replicate 2 block).flatten ++ marker ++ marker
  have hword : F = X ++ S ++ Y := hXY.symm
  have hSlength : S.length = 2 * block.length + 2 * marker.length := by
    simp only [S, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hfirst : F = X ++ marker ++ (marker ++ H ++ block ++ marker ++ marker ++ Y) := by
    rw [hword]
    simp only [S, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, hblock, List.append_assoc]
  have hlast : F = (X ++ (List.replicate 2 block).flatten ++ marker) ++ marker ++ Y := by
    simpa only [S, List.append_assoc] using hword
  have hleft : D.length < X.length + marker.length := by
    by_contra hlong
    apply hD
    exact isInfix_of_literal_interval_containment F X marker
      (marker ++ H ++ block ++ marker ++ marker ++ Y) [] D (z ++ E)
        hfirst (by simpa only [List.nil_append, List.append_assoc] using hF)
        (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
  have hright : X.length + 2 * block.length + marker.length < D.length + z.length := by
    by_contra hbefore
    apply hE
    apply isInfix_of_literal_interval_containment F
      (X ++ (List.replicate 2 block).flatten ++ marker) marker Y (D ++ z) E [] hlast
        (by simpa only [List.append_nil] using hF)
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    · have htotal := congrArg List.length hF
      have htotal' := congrArg List.length hlast
      simp only [List.length_append] at htotal htotal' ⊢
      omega
  have htotal := congrArg List.length hword
  simp only [List.length_append, hSlength] at htotal
  obtain ⟨P, v, Q, hvword, hP, hvlen⟩ := exists_literal_interval_decomposition F
    (X.length + marker.length) (X.length + 2 * block.length + marker.length)
      (by omega) (by omega)
  have hvlen' : v.length = 2 * block.length := by omega
  have hvS : v <:+: S := isInfix_of_literal_interval_containment F P v Q X S Y
    hvword hword (by omega) (by rw [hSlength]; omega)
  have hvz : v <:+: z := isInfix_of_literal_interval_containment F P v Q D z E
    hvword hF (by omega) (by omega)
  have hSpre : S <+: (List.replicate 3 block).flatten := by
    refine ⟨H, ?_⟩
    simp only [S, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, hblock, List.append_assoc]
  exact ⟨v, hvS.trans hSpre.isInfix, hvz, hvlen'⟩

end ART
