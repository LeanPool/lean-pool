/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:367-370
- step: a position outside the convex strip V lies on one side of all of V.
- excerpt: aec.tex 4756 "Since V is convex in J, this hull meets J in exactly V. Thus its old
  complement is still J \ V, and the side of this convex hull on the old complement is the side of
  the original strip."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_side {J : Type u} [LinearOrder J] {V : Set J} (hV : V.OrdConnected)
    {x : J} (hx : x ∉ V) : (∀ w ∈ V, x < w) ∨ (∀ w ∈ V, w < x) := by
  by_cases h₁ : ∀ w ∈ V, x < w
  · exact Or.inl h₁
  · refine Or.inr fun w₂ hw₂ => ?_
    obtain ⟨w₁, hw₁, hlt⟩ : ∃ w₁ ∈ V, ¬ x < w₁ := by simpa using h₁
    rcases lt_or_ge w₂ x with h | h
    · exact h
    · have h₁' : w₁ ≤ x := not_lt.mp hlt
      exact absurd (hV.out hw₁ hw₂ ⟨h₁', h⟩) hx

end
end AEC
