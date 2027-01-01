/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterDistance
public import LeanPool.SignedSwitchChoices.TraceCounterFive

/-!
# A closed two-colouring for switches of a five-cycle

The subscript records the cyclic order after vertex 0. Reversal on the
remaining four labels is even. The two lists follow the sign of that
order. Only closure and exclusion of the final graph are needed.
-/

@[expose] public section
namespace TraceCounter.Five

/-- The five-cycle with cyclic order 0, 1, 2, 4, 3. -/
def c1243 : Graph 5 := [(0,1),(0,3),(1,2),(2,4),(3,4)]
/-- The five-cycle with cyclic order 0, 1, 3, 2, 4. -/
def c1324 : Graph 5 := [(0,1),(0,4),(1,3),(2,3),(2,4)]
/-- The five-cycle with cyclic order 0, 1, 3, 4, 2. -/
def c1342 : Graph 5 := [(0,1),(0,2),(1,3),(2,4),(3,4)]
/-- The five-cycle with cyclic order 0, 1, 4, 2, 3. -/
def c1423 : Graph 5 := [(0,1),(0,3),(1,4),(2,3),(2,4)]
/-- The five-cycle with cyclic order 0, 1, 4, 3, 2. -/
def c1432 : Graph 5 := [(0,1),(0,2),(1,4),(2,3),(3,4)]
/-- The five-cycle with cyclic order 0, 2, 1, 4, 3. -/
def c2143 : Graph 5 := [(0,2),(0,3),(1,2),(1,4),(3,4)]
/-- The five-cycle with cyclic order 0, 2, 3, 1, 4. -/
def c2314 : Graph 5 := [(0,2),(0,4),(1,3),(1,4),(2,3)]
/-- The five-cycle with cyclic order 0, 3, 1, 2, 4. -/
def c3124 : Graph 5 := [(0,3),(0,4),(1,2),(1,3),(2,4)]
/-- The five-cycle with cyclic order 0, 3, 2, 1, 4. -/
def c3214 : Graph 5 := [(0,3),(0,4),(1,2),(1,4),(2,3)]

/-- The six five-cycles whose vertex order after 0 is an even permutation of 1, 2, 3, 4. -/
def evenCycles : List (Graph 5) := [G,c1342,c1423,c2143,c2314,c3124]
/-- The six five-cycles whose vertex order after 0 is an odd permutation of 1, 2, 3, 4. -/
def oddCycles : List (Graph 5) := [H,c1243,c1324,c1432,G',c3214]

/-- Membership of an unlabelled edge *list* up to reordering.
The five vertex labels themselves are fixed. -/
abbrev Painted (X : Graph 5) (D : List (Graph 5)) : Prop :=
  ∃ Z ∈ D, X.Perm Z

/-- The given edge list followed by a copy with the endpoints of each entry reversed. -/
def oriented (X : Graph 5) : Graph 5 := X ++ X.map Prod.swap

private theorem directed {X : Graph 5} {a b : Fin 5} (h : edge a b ∈ X) :
    (a,b) ∈ oriented X := by
  unfold edge at h
  unfold oriented
  rw [List.mem_append]
  split at h
  · exact Or.inl h
  · exact Or.inr (List.mem_map.mpr ⟨(b,a),h,rfl⟩)

/-- For a fixed list, examine only pairs of its oriented edges.
The two new edges must both be absent and the endpoints distinct. -/
abbrev ColourStep (X : Graph 5) (D : List (Graph 5)) : Prop :=
  ∀ e ∈ oriented X, ∀ f ∈ oriented X,
    [e.1,e.2,f.1,f.2].Nodup →
    edge e.1 f.1 ∉ X → edge e.2 f.2 ∉ X →
    Painted (edge e.1 f.1 :: edge e.2 f.2 ::
      (X.erase (edge e.1 e.2)).erase (edge f.1 f.2)) D

theorem ColourStep.transfer {X Y Z : Graph 5} {D : List (Graph 5)}
    {a b c d : Fin 5} (h : ColourStep Z D) (p : X.Perm Z)
    (sw : Switch X Y a b c d) : Painted Y D := by
  obtain ⟨hn,hab,hcd,hac,hbd,q⟩ := switchPermLeft sw p
  obtain ⟨V,hv,r⟩ := h (a,b) (directed hab) (c,d) (directed hcd) hn hac hbd
  exact ⟨V,hv,q.trans r⟩

theorem step1234 : ColourStep G oddCycles := by decide +kernel

end TraceCounter.Five
