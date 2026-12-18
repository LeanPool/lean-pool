/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Model

/-!
# Counting after a letter split

The old occurrences of the chosen letter are partitioned by a set of
positions. If a parallel bigon is used, each of the two names also
receives one new occurrence, with multiplicity equal to the number of
mixed source edges. The equivalences below are on occurrences before
filtering by level, so the same data determine all levels at once.
-/

@[expose] public section

open Finset CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- A new letter has a specified set of old positions and possibly
one extra position with positive multiplicity. -/
structure OccurrenceReindex (m n : Model.{u}) (a : Fin n.letters)
    (S : Finset (Fin m.positions)) (q : ℕ) where
  /-- Identify new occurrences with retained original occurrences and the distinguished extra
  occurrence when present. -/
  positions : ↥(n.X.occ a) ≃ (↥S ⊕ Fin (if 0 < q then 1 else 0))
  multiplicity : ∀ p : n.X.occ a, n.X.k (n.X.owner p.val) =
    Sum.elim (fun s : S => m.X.k (m.X.owner s.val)) (fun _ => q) (positions p)

namespace OccurrenceReindex

variable {m n : Model.{u}} {a : Fin n.letters} {S : Finset (Fin m.positions)} {q : ℕ}
  (h : OccurrenceReindex m n a S q)
include h

theorem bound {p : Fin n.positions} (hp : p ∈ n.X.occ a) :
    n.X.k (n.X.owner p) ≤ max m.height q := by
  rw [h.multiplicity ⟨p,hp⟩]
  cases h.positions ⟨p,hp⟩ with
  | inl s => exact (m.bound _).trans (le_max_left _ _)
  | inr _ => exact le_max_right _ _

theorem count (d : ℕ) : (n.X.positions a d).card =
    (S.filter fun p => d ≤ m.X.k (m.X.owner p)).card +
      (if 0 < q ∧ d ≤ q then 1 else 0) := by
  let weight : (↥S ⊕ Fin (if 0 < q then 1 else 0)) → ℕ :=
    Sum.elim (fun s : S => m.X.k (m.X.owner s.val)) (fun _ => q)
  let score (k : ℕ) : ℕ := if d ≤ k then 1 else 0
  rw [Diagram.positions,card_filter,card_filter,← sum_attach,← sum_attach S,
    attach_eq_univ,attach_eq_univ]
  calc
    _ = ∑ z, score (weight z) := by
      apply Fintype.sum_equiv h.positions
      intro p
      exact congrArg score (h.multiplicity p)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) rfl ?_
      change (∑ _ : Fin (if 0 < q then 1 else 0), score q) = _
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      by_cases hq : 0 < q <;> simp [hq,score]

end OccurrenceReindex

/-- The old name keeps the part in H. The fresh name gets its complement.
All other names retain their occurrences and have no extra position. -/
structure SplitReindex (m n : Model.{u}) (i : Fin m.dirs)
    (H : Finset (Fin m.positions)) where
  /-- Index the new generators by original generators and the added generator. -/
  letters : Option (Fin m.letters) ≃ Fin n.letters
  /-- The unchanged occurrence correspondence for a generator other than the split generator. -/
  other : ∀ a, a ≠ m.X.letter i →
    OccurrenceReindex m n (letters (some a)) (m.X.occ a) 0
  /-- The occurrence correspondence for the part of the split generator inside the selected set. -/
  left : OccurrenceReindex m n (letters (some (m.X.letter i)))
    (m.X.occ (m.X.letter i) ∩ H) (mixedEdges m.X i H).card
  /-- The occurrence correspondence for the complementary part represented by the new generator. -/
  right : OccurrenceReindex m n (letters none)
    (m.X.occ (m.X.letter i) \ H) (mixedEdges m.X i H).card

namespace SplitReindex

variable {m n : Model.{u}} {i : Fin m.dirs} {H : Finset (Fin m.positions)}
  (h : SplitReindex m n i H)
include h

theorem height : n.height ≤ max m.height (mixedEdges m.X i H).card := by
  apply Finset.sup_le
  intro j _
  obtain ⟨p,rfl⟩ := n.W.nonempty j
  obtain ⟨a,ha⟩ := h.letters.surjective (n.X.letter (n.W.start p))
  have hp := (n.W.occurs _ p).mpr ha.symm
  cases a with
  | none => exact h.right.bound hp
  | some a =>
    by_cases he : a = m.X.letter i
    · subst a
      exact h.left.bound hp
    · exact ((h.other a he).bound hp).trans (max_le_max le_rfl (Nat.zero_le _))

theorem other_count (a : Fin m.letters) (ha : a ≠ m.X.letter i) (d : ℕ) :
    (n.X.positions (h.letters (some a)) d).card = (m.X.positions a d).card := by
  simpa only [Diagram.positions,lt_self_iff_false,false_and,ite_false,add_zero]
    using (h.other a ha).count d

theorem left_count (d : ℕ) :
    (n.X.positions (h.letters (some (m.X.letter i))) d).card =
      (m.X.positions (m.X.letter i) d ∩ H).card +
      (if 0 < (mixedEdges m.X i H).card ∧ d ≤ (mixedEdges m.X i H).card then 1 else 0) := by
  rw [h.left.count,Diagram.positions,filter_inter]

theorem right_count (d : ℕ) :
    (n.X.positions (h.letters none) d).card =
      (m.X.positions (m.X.letter i) d \ H).card +
      (if 0 < (mixedEdges m.X i H).card ∧ d ≤ (mixedEdges m.X i H).card then 1 else 0) := by
  rw [h.right.count]
  refine congrArg₂ (· + ·) (congrArg Finset.card ?_) rfl
  ext p
  simp only [Diagram.positions,mem_sdiff,mem_filter]
  exact and_assoc.trans (and_congr_right (fun _ => and_comm) |>.trans and_assoc.symm)

theorem letter_sum (d : ℕ) (g : ℕ → ℕ) :
    let a := m.X.letter i
    let q := (mixedEdges m.X i H).card
    let b := if 0 < q ∧ d ≤ q then 1 else 0
    ∑ c, g (n.X.positions c d).card =
      g ((m.X.positions a d ∩ H).card + b) + g ((m.X.positions a d \ H).card + b) +
        ∑ c ∈ univ.erase a, g (m.X.positions c d).card := by
  dsimp only
  rw [← h.letters.sum_comp (fun c => g (n.X.positions c d).card),Fintype.sum_option,
    ← add_sum_erase univ (fun c => g (n.X.positions (h.letters (some c)) d).card)
      (mem_univ (m.X.letter i)),h.left_count,h.right_count,← add_assoc,add_comm
        (g ((m.X.positions (m.X.letter i) d \ H).card + _))]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro c hc
  exact congrArg g (h.other_count c (mem_erase.mp hc).1 d)

theorem complexity : n.complexity =
    splitProfile m.X (m.X.letter i) H (mixedEdges m.X i H).card := by
  funext d
  refine Prod.ext ?_ (h.letter_sum d present)
  change (∑ c, (n.X.positions c d).card) = m.X.lengths d +
    2 * (if 0 < (mixedEdges m.X i H).card ∧ d ≤ (mixedEdges m.X i H).card then 1 else 0)
  have he := h.letter_sum d id
  dsimp only [id] at he
  rw [he,Diagram.lengths,← add_sum_erase univ
    (fun c => (m.X.positions c d).card) (mem_univ (m.X.letter i))]
  have hc := card_inter_add_card_sdiff (m.X.positions (m.X.letter i) d) H
  omega

theorem counts : n.height ≤ max m.height (mixedEdges m.X i H).card ∧
    n.complexity = splitProfile m.X (m.X.letter i) H (mixedEdges m.X i H).card :=
  ⟨h.height,h.complexity⟩

end SplitReindex
end WhiteheadDirect.Model
