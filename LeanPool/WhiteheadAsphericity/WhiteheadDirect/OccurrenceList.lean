/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordMap

/-!
# Numbering occurrences without changing their order

The old list on each retained face is a list of positions of the old
diagram. The new indices biject onto its entries across all faces.
-/
@[expose] public section

namespace WhiteheadDirect
noncomputable section

/-- Cyclic position lists refining the original words while recording owners and projections. -/
structure OccurrenceList {J R P : Type} (pos : R → P) (own : R → J) (old : J → List P) where
  /-- The list of refined occurrences for each word. -/
  word : J → List R
  map : ∀ j, (word j).map pos = old j
  nodup : ∀ j, (word j).Nodup
  /-- The cyclic successor on the refined occurrence lists. -/
  cycle : WordCycle word own

namespace OccurrenceList

variable {J R P : Type} (pos : R → P) (own : R → J) (old : J → List P)

theorem exists_list (inj : Function.Injective pos)
    (mem : ∀ j p, p ∈ old j ↔ ∃ r, pos r = p ∧ own r = j)
    (nd : ∀ j, (old j).Nodup) (ne : ∀ j, old j ≠ []) :
    Nonempty (OccurrenceList pos own old) := by
  have rep (j : J) (p : {p // p ∈ old j}) : ∃ r, pos r = p.val ∧ own r = j :=
    (mem _ _).mp p.property
  choose pick spec using rep
  let w (j : J) := (old j).attach.map (pick j)
  have eq (j : J) : (w j).map pos = old j := by
    unfold w
    rw [List.map_map, show pos ∘ pick j = Subtype.val from funext fun p => (spec j p).1]
    simp
  have hw (j : J) (p : R) : p ∈ w j ↔ own p = j := by
    have ih : pos p ∈ old j ↔ p ∈ w j := by
      conv => lhs; rw [← eq j]
      exact List.mem_map_of_injective inj
    rw [← ih, mem]
    exact ⟨fun ⟨r, hr, hj⟩ => inj hr ▸ hj, fun hj => ⟨p, rfl, hj⟩⟩
  have nodup (j : J) : (w j).Nodup :=
    List.Nodup.of_map pos ((eq j).symm ▸ nd j)
  have nonempty (j : J) : w j ≠ [] := by
    intro he
    exact ne j ((eq j).symm.trans (by rw [he]; rfl))
  exact ⟨⟨w, eq, nodup, WordCycle.build w own hw nodup nonempty⟩⟩

end OccurrenceList

/-- An orientation of an old letter, restricted to a subalphabet. -/
structure Alphabet {D B D' B' : Type} (d : D ≃ B × Bool) (d' : D' ≃ B' × Bool)
    (name : B' → B) where
  inj : Function.Injective name

namespace Alphabet
variable {D B D' B' : Type} {d : D ≃ B × Bool} {d' : D' ≃ B' × Bool}
    {name : B' → B} (a : Alphabet d d' name)

/-- Map a refined direction to its original generator and orientation. -/
def send (_ : Alphabet d d' name) (i : D') : D :=
  d.symm (name (d' i).1, (d' i).2)

theorem injective : Function.Injective a.send := by
  intro i j he
  have eq := d.symm.injective he
  exact d'.injective (Prod.ext (a.inj (congrArg Prod.fst eq)) (Prod.mk.inj eq).2)

theorem onto (i : D) (mem : ∃ b, name b = (d i).1) : ∃ j, a.send j = i := by
  obtain ⟨b, hb⟩ := mem
  exact ⟨d'.symm (b, (d i).2), by simp [send, hb]⟩

theorem inverse (i : D') :
    a.send (d'.symm ((d' i).1, !(d' i).2)) =
      d.symm ((d (a.send i)).1, !(d (a.send i)).2) := by
  simp [send]

end Alphabet
end
end WhiteheadDirect
