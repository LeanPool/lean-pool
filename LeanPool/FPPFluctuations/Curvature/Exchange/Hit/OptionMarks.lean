/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkIndices
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Data.Nat.Find

/-! The chronological order on marks of an option keeps both sides of each displacement. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Position of a mark in the three consecutive option supports, retaining separate positions
for the exit before a displacement and the entry after it. -/
def hitOptionMark {L d m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ)
    (box : Fin 4 → Set (Vertex 1)) (central : Vertex 1 → Prop) (n : ℕ) : Prop :=
  hitMarkedIndex L box central W.pre n ∨
    (∃ j, n = W.pre.length + 1 + j ∧ hitMarkedIndex L box central W.mid j) ∨
    (∃ j, n = W.pre.length + 1 + (W.mid.length + 1) + j ∧ hitMarkedIndex L box central W.post j)

/-- There is a first and a last mark in the concatenated order whenever one of the three
pieces visits a box or contains a central support vertex. -/
theorem hit_option_first_last_marks {L d m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ)
    (box : Fin 4 → Set (Vertex 1)) (central : Vertex 1 → Prop)
    (hmark : (∃ j, VisitsBox L (box j) W.pre ∨ VisitsBox L (box j) W.mid ∨ VisitsBox L (box j)
    W.post) ∨
      ∃ x, (x ∈ W.pre.support ∨ x ∈ W.mid.support ∨ x ∈ W.post.support) ∧ central x) :
    ∃ a b, hitOptionMark W box central a ∧ hitOptionMark W box central b ∧ a ≤ b ∧
      ∀ n, hitOptionMark W box central n → a ≤ n ∧ n ≤ b := by
  classical
  have he : ∃ n, hitOptionMark W box central n := by
    have hpre (h : (∃ j, VisitsBox L (box j) W.pre) ∨ ∃ x ∈ W.pre.support, central x) :
        ∃ n, hitOptionMark W box central n := by
      obtain ⟨j, hj⟩ := hit_exists_markedIndex L box central W.pre h
      exact ⟨j, Or.inl hj⟩
    have hmid (h : (∃ j, VisitsBox L (box j) W.mid) ∨ ∃ x ∈ W.mid.support, central x) :
        ∃ n, hitOptionMark W box central n := by
      obtain ⟨j, hj⟩ := hit_exists_markedIndex L box central W.mid h
      exact ⟨_, Or.inr (Or.inl ⟨j, rfl, hj⟩)⟩
    have hpost (h : (∃ j, VisitsBox L (box j) W.post) ∨ ∃ x ∈ W.post.support, central x) :
        ∃ n, hitOptionMark W box central n := by
      obtain ⟨j, hj⟩ := hit_exists_markedIndex L box central W.post h
      exact ⟨_, Or.inr (Or.inr ⟨j, rfl, hj⟩)⟩
    rcases hmark with ⟨j, h | h | h⟩ | ⟨x, h | h | h, hc⟩
    · exact hpre (Or.inl ⟨j, h⟩)
    · exact hmid (Or.inl ⟨j, h⟩)
    · exact hpost (Or.inl ⟨j, h⟩)
    · exact hpre (Or.inr ⟨x, h, hc⟩)
    · exact hmid (Or.inr ⟨x, h, hc⟩)
    · exact hpost (Or.inr ⟨x, h, hc⟩)
  let N := W.pre.length + 1 + (W.mid.length + 1) + W.post.length
  have hN n (hn : hitOptionMark W box central n) : n ≤ N := by
    rcases hn with hp | ⟨j, rfl, hm⟩ | ⟨j, rfl, hq⟩
    · have hp' := hp.1
      dsimp [N]
      omega
    · have hm' := hm.1
      dsimp [N]
      omega
    · exact Nat.add_le_add_left hq.1 _
  let a := Nat.find he
  let b := Nat.findGreatest (hitOptionMark W box central) N
  have ha : hitOptionMark W box central a := Nat.find_spec he
  have hb : hitOptionMark W box central b := Nat.findGreatest_spec (hN a ha) ha
  exact ⟨a, b, ha, hb, Nat.find_min' he hb,
    fun j hj => ⟨Nat.find_min' he hj, Nat.le_findGreatest (hN j hj) hj⟩⟩

end FPPCurvature
