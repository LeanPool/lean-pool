/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.ART.Turns.OutputSuffix

/-! # Consuming the whole inverse tail in the second turn product -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the first inverse tail fits inside the right periodic input, their
full cancellation consumes it completely. Only the two no-middle output
positions remain, with a proper right tail when the supplied length bound holds. -/
theorem exists_no_middle_turn_output_of_short_tail {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (F C : FreeGroup (Fin m)) (hF : F ∈ canonicalWords n i)
    (hC : C ∈ canonicalWords n i)
    (L D V Y R a b : List (Fin m × Bool)) (ha : 0 < a.length) (hb : b <+: a)
    (N J s : ℕ) (hs : 0 < s) (hsN : s ≤ N)
    (hwordF : F.toWord = L ++ D ++ V ++ FreeGroup.invRev Y)
    (hwordC : C.toWord = Y ++ (List.replicate N a).flatten ++ b ++ R)
    (hV : FreeGroup.invRev V <+: (List.replicate J a).flatten)
    (hshort : V.length ≤ ((List.replicate N a).flatten ++ b).length)
    (hlong : (N - s) * a.length < V.length) :
    ∃ q e₁ e₂ e₃ : FreeGroup (Fin m), IsCanonicalTriangle n i e₁ e₂ e₃ ∧
      q.toWord <:+ (List.replicate s a).flatten ++ b ++ R ∧
      q.toWord.length < ((List.replicate s a).flatten ++ b ++ R).length ∧
      ((∃ D' : List (Fin m × Bool), D' ≠ [] ∧ D' <+: D ∧
          (rankCanonicalForm n i (F * C)).toWord = L ++ D' ++ e₃.toWord ++ q.toWord) ∨
        ∃ L' : List (Fin m × Bool), L' <+: L ∧
          (rankCanonicalForm n i (F * C)).toWord = L' ++ e₃.toWord ++ q.toWord) := by
  obtain ⟨p, q, c, e₁, e₂, e₃, hE, hreal, X₀, hc, hpositions⟩ :=
    exists_selected_three_turn_output_positions hcore F C hF hC L D V Y
      ((List.replicate N a).flatten ++ b ++ R) hwordF
        (by simpa only [List.append_assoc] using hwordC)
  obtain ⟨_, hleft, hright, hred, _⟩ :=
    (triangleRealizes_iff n i F C p q c e₁ e₂ e₃).mp hreal
  have hperiod : (List.replicate N a).flatten ++ b <+: (List.replicate (N + 1) a).flatten := by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hcancel := cancellation_length_ge_aligned_periodic_tails F C (L ++ D) V Y
    ((List.replicate N a).flatten ++ b) R a (p.toWord ++ e₁.toWord)
      (e₂.toWord ++ q.toWord) c.toWord
        (by simpa only [List.append_assoc] using hwordF)
        (by simpa only [List.append_assoc] using hwordC) J (N + 1) hV hperiod hleft
        (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright)
        (by simpa only [List.append_assoc] using hred)
  rw [min_eq_left hshort, hc, List.length_append, FreeGroup.invRev_length] at hcancel
  have htail := right_context_proper_suffix_of_aligned_periodic_tails F C
    (L ++ D) V Y R a b (p.toWord ++ e₁.toWord) e₂.toWord q.toWord c.toWord
      ha hb N s J hs hsN (by simpa only [List.append_assoc] using hwordF)
        hwordC hV hlong hleft
        (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright) hred
  refine ⟨q, e₁, e₂, e₃, hE, htail.1, htail.2, ?_⟩
  rcases hpositions with ⟨v', hvne, hVword, _⟩ | hside | hleftside
  · have hlen := congrArg List.length hVword
    have hvpos := List.length_pos_iff.mpr hvne
    simp only [List.length_append] at hlen
    omega
  · obtain ⟨D', hne, hprefix, _, houtput⟩ := hside
    exact Or.inl ⟨D', hne, hprefix, houtput⟩
  · exact Or.inr hleftside

end BurnsideX.Proof
