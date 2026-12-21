/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Model

/-!
# Effect of deleting a support on height and complexity

Only the old names of the surviving letters and positions, their
incidence and the multiplicity at each position are needed here.
Every new face has a position. This also controls height when deletion
removes all positions, since in that case there are no new faces.
-/

@[expose] public section

open Finset CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- Reindex the letters outside the support and the occurrences whose
letter and owner both survive. No cyclic order is needed for counting. -/
structure DeleteReindex (m n : Model.{u}) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) where
  /-- Identify each reduced generator with an original generator that survives the deletion. -/
  letters : Fin n.letters ≃ {a : Fin m.letters // a ∉ L}
  /-- Identify each reduced occurrence with an original occurrence whose word and letter survive. -/
  positions : Fin n.positions ≃ {p : Fin m.positions //
    m.X.owner p ∉ F ∧ m.X.letter (m.W.start p) ∉ L}
  label : ∀ p, (letters (n.X.letter (n.W.start p))).val =
    m.X.letter (m.W.start (positions p).val)
  multiplicity : ∀ p, n.X.k (n.X.owner p) = m.X.k (m.X.owner (positions p).val)

namespace DeleteReindex
variable {m n : Model.{u}} {F : Finset (Fin m.faces)} {L : Finset (Fin m.letters)}
  (h : DeleteReindex m n F L)

include h

theorem height : n.height ≤ m.height := by
  apply Finset.sup_le
  intro j _
  obtain ⟨p,rfl⟩ := n.W.nonempty j
  rw [h.multiplicity]
  exact m.bound _

theorem position_iff (a : Fin n.letters) (d : ℕ) (p : Fin n.positions) :
    p ∈ n.X.positions a d ↔
      (h.positions p).val ∈ m.X.positions (h.letters a).val d := by
  simp only [Diagram.positions,mem_filter,n.W.occurs,m.W.occurs,h.multiplicity]
  refine and_congr_left (fun _ => ?_)
  rw [← h.label]
  exact ⟨fun he => congrArg (fun b => (h.letters b).val) he,
    fun he => h.letters.injective (Subtype.ext he)⟩

theorem count (a : Fin n.letters) (d : ℕ) :
    (n.X.positions a d).card = remaining m.X F L (h.letters a).val d := by
  unfold remaining
  refine card_bij (fun p _ => (h.positions p).val) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(h.position_iff a d p).mp hp,
      (h.positions p).property.1,(h.letters a).property⟩
  · intro p _ q _ he
    exact h.positions.injective (Subtype.ext he)
  · intro p hp
    obtain ⟨ho,hF,hL⟩ := mem_filter.mp hp
    have hl := (m.W.occurs _ p).mp (mem_filter.mp ho).1
    obtain ⟨q,hq⟩ := h.positions.surjective ⟨p,hF,hl.symm ▸ hL⟩
    have he : (h.positions q).val = p := congrArg Subtype.val hq
    exact ⟨q,(h.position_iff a d q).mpr (he.symm ▸ ho),he⟩

/-- Deleted letters contribute zero to both coordinates. -/
theorem letter_sum (d : ℕ) (g : ℕ → ℕ) (zero : g 0 = 0) :
    ∑ a, g (n.X.positions a d).card = ∑ a, g (remaining m.X F L a d) := by
  let S := (univ : Finset (Fin m.letters)).filter (fun a => a ∉ L)
  calc
    _ = ∑ a ∈ S, g (remaining m.X F L a d) := by
      refine sum_bij (fun a _ => (h.letters a).val) ?_ ?_ ?_ ?_
      · exact fun a _ => mem_filter.mpr ⟨mem_univ _,(h.letters a).property⟩
      · exact fun _ _ _ _ he => h.letters.injective (Subtype.ext he)
      · intro a ha
        obtain ⟨b,hb⟩ := h.letters.surjective ⟨a,(mem_filter.mp ha).2⟩
        exact ⟨b,mem_univ _,congrArg Subtype.val hb⟩
      · exact fun a _ => congrArg g (h.count a d)
    _ = _ := by
      apply sum_subset (subset_univ S)
      intro a _ ha
      have hl : a ∈ L := by
        by_contra hn
        exact ha (mem_filter.mpr ⟨mem_univ _,hn⟩)
      simp [remaining,hl,zero]

theorem complexity : n.complexity = deleteProfile m.X F L := by
  funext d
  exact Prod.ext (h.letter_sum d id rfl) (h.letter_sum d present (by simp [present]))

theorem counts : n.height ≤ m.height ∧ n.complexity = deleteProfile m.X F L :=
  ⟨h.height,h.complexity⟩

end DeleteReindex
end WhiteheadDirect.Model
