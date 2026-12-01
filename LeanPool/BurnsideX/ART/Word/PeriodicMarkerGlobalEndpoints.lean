/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerEndpointLosses
public import LeanPool.BurnsideX.ART.Word.EndpointLossCount

/-! # Lower bounds on the number of marked endpoints -/

@[expose] public section

namespace ART

/-- Keep the SAME finite marker phase when the two enclosing endpoint
fractions change. The literal original crop fixes its global position. -/
theorem periodic_marker_global_endpoint_count_lower_bound {α : Type*}
    (word originalPre originalPost L u middle w R U V block marker H b₂ e₂ : List α)
    (M : ℕ) (hM : 3 ≤ M)
    (hPower : word = originalPre ++ U ++ (List.replicate M block).flatten ++ V ++ originalPost)
    (hWord : word = L ++ u ++ middle ++ w ++ R)
    (hBefore : L.length ≤ originalPre.length)
    (hAfter : (originalPre ++ U ++ (List.replicate M block).flatten ++ V).length ≤
      (L ++ u ++ middle ++ w).length)
    (hBlock : block = marker ++ H) (hPhase : block = V ++ U)
    (hb₂ : b₂ <+: marker) (he₂ : e₂ <:+ marker)
    (hSmall : b₂.length + e₂.length ≤ marker.length)
    (hLeftSpan : ¬block ++ marker <:+: u)
    (hRightSpan : ¬block ++ marker <:+: w)
    (hLeftExtension : ¬e₂ ++ H ++ marker <:+: u)
    (hRightExtension : ¬block ++ b₂ <:+: w) :
    M - 3 ≤ ((Finset.range M).filter (fun k =>
      (L ++ u).length ≤ (originalPre ++ U).length + k * block.length ∧
        (originalPre ++ U).length + k * block.length + marker.length ≤
          (L ++ u ++ middle).length)).card := by
  classical
  have hLPrefix : L <+: word :=
    ⟨u ++ middle ++ w ++ R, by simpa only [List.append_assoc] using hWord.symm⟩
  have hOriginalPrefix : originalPre <+: word :=
    ⟨U ++ (List.replicate M block).flatten ++ V ++ originalPost,
      by simpa only [List.append_assoc] using hPower.symm⟩
  obtain ⟨P, hP⟩ := List.prefix_of_prefix_length_le hLPrefix hOriginalPrefix hBefore
  have hRSuffix : R <:+ word := ⟨L ++ u ++ middle ++ w, by
    simpa only [List.append_assoc] using hWord.symm⟩
  have hOriginalSuffix : originalPost <:+ word :=
    ⟨originalPre ++ U ++ (List.replicate M block).flatten ++ V, by
      simpa only [List.append_assoc] using hPower.symm⟩
  have hRLength : R.length ≤ originalPost.length := by
    have hLength := congrArg List.length (hWord.symm.trans hPower)
    simp only [List.length_append] at hLength hAfter ⊢
    omega
  obtain ⟨Q, hQ⟩ := List.suffix_of_suffix_length_le hRSuffix hOriginalSuffix hRLength
  have hLocal : u ++ middle ++ w =
      P ++ U ++ (List.replicate M block).flatten ++ V ++ Q := by
    apply List.append_cancel_left (as := L)
    apply List.append_cancel_right (bs := R)
    simpa only [← hP, ← hQ, List.append_assoc] using hWord.symm.trans hPower
  obtain ⟨left, right, hBudget, hInside⟩ := periodic_marker_combined_endpoint_losses
    (u ++ middle ++ w) u middle w P Q U V block marker H b₂ e₂ rfl
      hBlock hPhase M hM hLocal hb₂ he₂ hSmall
      hLeftSpan hRightSpan hLeftExtension hRightExtension
  apply range_filter_card_lower_bound_of_endpoint_losses M M 3 left right _ (by omega)
  intro k hk hkM
  have h := hInside k hk hkM
  have hPLength := congrArg List.length hP
  simp only [List.length_append] at h hPLength ⊢
  omega

end ART
