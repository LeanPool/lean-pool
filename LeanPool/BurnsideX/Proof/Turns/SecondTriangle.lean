/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OutputCases

/-! # The second turn triangle with a nonempty complement remainder -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A nonempty suffix of the literal complement protects the second seam.
The actual second triangle then gives the three output positions, without a
lower bound on the remaining middle's measure. -/
theorem exists_second_turn_triangle_of_complement_remainder {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (F C : FreeGroup (Fin m)) (hF : F ∈ canonicalWords n i)
    (hC : C ∈ canonicalWords n i)
    (L D v V d₂ R T : List (Fin m × Bool))
    (hfirst : v = d₂ ++ V) (hV : V ≠ [])
    (hwordF : F.toWord = L ++ D ++ V ++ T)
    (hwordC : C.toWord = FreeGroup.invRev T ++ R)
    (hredv : FreeGroup.IsReduced (v ++ R)) :
    ∃ p q e₁ e₂ e₃ : FreeGroup (Fin m), IsCanonicalTriangle n i e₁ e₂ e₃ ∧
      p.toWord ++ e₁.toWord = L ++ D ++ V ∧ e₂.toWord ++ q.toWord = R ∧
      ((∃ v' : List (Fin m × Bool), v' ≠ [] ∧ V = v' ++ e₁.toWord ∧
          (rankCanonicalForm n i (F * C)).toWord = L ++ D ++ v' ++ e₃.toWord ++ q.toWord) ∨
        (∃ D' : List (Fin m × Bool), D' ≠ [] ∧ D' <+: D ∧
          (rankCanonicalForm n i (F * C)).toWord = L ++ D' ++ e₃.toWord ++ q.toWord) ∨
        ∃ L' : List (Fin m × Bool), L' <+: L ∧
          (rankCanonicalForm n i (F * C)).toWord = L' ++ e₃.toWord ++ q.toWord) := by
  have hFred : FreeGroup.IsReduced F.toWord := FreeGroup.isReduced_toWord
  have hleftred : FreeGroup.IsReduced (L ++ D ++ V) := by
    apply hFred.infix
    exact ⟨[], T, by simpa only [List.nil_append] using hwordF.symm⟩
  have hrightred : FreeGroup.IsReduced (V ++ R) := by
    apply hredv.infix
    exact ⟨d₂, [], by simp only [hfirst, List.append_nil, List.append_assoc]⟩
  have hseam : FreeGroup.IsReduced ((L ++ D ++ V) ++ R) :=
    FreeGroup.IsReduced.append_overlap hleftred hrightred hV
  obtain ⟨p, q, e₁, e₂, e₃, hE, hp, hq, houtput⟩ :=
    exists_triangle_after_known_cancellation hcore F C hF hC (L ++ D ++ V) R T
      hwordF hwordC hseam
  have hcases := three_outputs_of_triangle_cut L D V p.toWord e₁.toWord e₃.toWord
    q.toWord (rankCanonicalForm n i (F * C)).toWord hp houtput
  refine ⟨p, q, e₁, e₂, e₃, hE, hp, hq, ?_⟩
  rcases hcases with hmiddle | hside | hleft
  · exact Or.inl hmiddle
  · obtain ⟨D', hne, hprefix, _, hword⟩ := hside
    exact Or.inr (Or.inl ⟨D', hne, hprefix, hword⟩)
  · exact Or.inr (Or.inr hleft)

end BurnsideX.Proof
