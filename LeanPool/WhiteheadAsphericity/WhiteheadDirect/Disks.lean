/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Components

/-!
The source word above each target face is specified position by position.
Number its copies from 0 to k - 1. The endpoint of each occurrence is a
genuine end of a source edge, so a loop still has two different ends.
In particular the hypotheses on flags used in the count follow from
these data.
-/
@[expose] public section

open Finset CyclicTowers.Counting
namespace WhiteheadDirect
variable {D A V E J P : Type*}

/-- Exchange the two ends of an oriented edge. -/
def reverseEnd (e : E × Bool) : E × Bool := (e.1,!e.2)

@[simp] theorem reverseEnd_twice (e : E × Bool) : reverseEnd (reverseEnd e) = e := by
  simp [reverseEnd]

/-- An orientation of each occurrence in each disk upstairs. Values at
indices greater than or equal to the multiplicity are immaterial. -/
structure Disks (X : Diagram D A V E J P) (W : X.CyclicWords) where
  /-- The end of the edge traced by an occurrence on a specified level. -/
  endAt : P → ℕ → E × Bool
  consistent : ∀ (e : E) (b : Bool), X.label (e, !b) = X.opp (X.label (e,b))
  labels : ∀ p t, t < X.k (X.owner p) → X.label (endAt p t) = W.start p
  joins : ∀ p t, t < X.k (X.owner p) →
    X.vertex (reverseEnd (endAt p t)) = X.vertex (endAt (W.next p) t)
  flags_start : ∀ p e, e ∈ X.flags (W.start p) p ↔
    ∃ t, t < X.k (X.owner p) ∧ endAt p t = e
  flags_end : ∀ p e, e ∈ X.flags (X.opp (W.start p)) p ↔
    ∃ t, t < X.k (X.owner p) ∧ reverseEnd (endAt p t) = e

namespace Disks
variable {X : Diagram D A V E J P} {W : X.CyclicWords} (U : Disks X W)

/-- Some active position of the disk diagram uses the given edge. -/
def Uses (e : E) : Prop := ∃ p t, t < X.k (X.owner p) ∧ (U.endAt p t).1 = e

theorem label_end (p : P) (t : ℕ) (ht : t < X.k (X.owner p)) :
    X.label (reverseEnd (U.endAt p t)) = X.opp (W.start p) :=
  (U.consistent _ _).trans (congrArg X.opp (U.labels p t ht))

theorem used_ends (e : E × Bool) (used : U.Uses e.1) :
    ∃ i, ∃ p ∈ X.occ (X.letter i), e ∈ X.flags i p := by
  obtain ⟨p,t,ht,h⟩ := used
  rcases end_cases (U.endAt p t).2 e.2 with b|b
  · exact ⟨W.start p,p,(W.occurs _ _).mpr rfl,(U.flags_start p e).mpr
      ⟨t,ht,Prod.ext h b⟩⟩
  · exact ⟨X.opp (W.start p),p,(W.occurs _ _).mpr (X.letter_opp _).symm,
      (U.flags_end p e).mpr ⟨t,ht,Prod.ext h b⟩⟩

private theorem flag_cases {i : D} {p : P} {e : E × Bool}
    (hp : p ∈ X.occ (X.letter i)) (he : e ∈ X.flags i p) :
    (i = W.start p ∧ ∃ t, t < X.k (X.owner p) ∧ U.endAt p t = e) ∨
    (i = X.opp (W.start p) ∧ ∃ t, t < X.k (X.owner p) ∧ reverseEnd (U.endAt p t) = e) := by
  rcases X.same_or_opposite ((W.occurs _ _).mp hp).symm with rfl|rfl
  · exact .inl ⟨rfl,(U.flags_start _ _).mp he⟩
  · exact .inr ⟨rfl,(U.flags_end _ _).mp he⟩

/-- The edge set of the union of closed faces can be read from either the
disk parametrizations or the source darts at occurrences in target words. -/
theorem uses_iff (e : E) : U.Uses e ↔ X.Uses e := by
  constructor
  · intro h
    obtain ⟨i,p,hp,he⟩ := U.used_ends (e,true) h
    exact ⟨i,p,hp,true,he⟩
  · rintro ⟨i,p,hp,b,h⟩
    rcases U.flag_cases hp h with ⟨_,t,ht,he⟩|⟨_,t,ht,he⟩ <;>
      exact ⟨p,t,ht,congrArg Prod.fst he⟩

include U in
theorem turns (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (reduced : ∀ i, ∀ p ∈ X.occ (X.letter i), X.other i p ≠ i) : X.Turns where
  reduced := reduced
  used e h := U.used_ends e ((U.uses_iff _).mpr h)
  realized i p hp e he := by
    rcases U.flag_cases hp he with ⟨rfl,t,ht,rfl⟩|⟨rfl,t,ht,rfl⟩
    · obtain ⟨q,rfl⟩ := X.predecessor W p
      have hh : t < X.k (X.owner q) := by rwa [W.same] at ht
      exact ⟨U.labels _ _ ht,reverseEnd (U.endAt q t),
        (U.uses_iff _).mp ⟨q,t,hh,rfl⟩,U.joins _ _ hh,(U.label_end q t hh).trans (back q).symm⟩
    · have hh : t < X.k (X.owner (W.next p)) := by rwa [W.same]
      exact ⟨U.label_end _ _ ht,U.endAt (W.next p) t,
        (U.uses_iff _).mp ⟨W.next p,t,hh,rfl⟩,(U.joins _ _ ht).symm,
        (U.labels _ _ hh).trans (W.turn p).symm⟩

end Disks
end WhiteheadDirect
