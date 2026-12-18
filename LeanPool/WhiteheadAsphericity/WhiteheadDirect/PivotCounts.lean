/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Model

/-!
# Counting the positions of a Whitehead move

Use the pivot's old letter number for the connecting edge. An occurrence
of that edge corresponds to a crossing indexed by its direction inside
the chosen part and its position. The correspondence is imposed once,
before filtering by multiplicity.
-/

@[expose] public section

open Finset CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- The crossing occurrences indexed by the cut direction at one end. -/
def pivotCrossings (m : Model) (H : Finset (Fin m.dirs)) :
    Finset (Σ _ : Fin m.dirs, Fin m.positions) :=
  H.sigma fun x => (m.X.occ (m.X.letter x)).filter fun p => m.X.other x p ∉ H

theorem pivotCrossings_card (m : Model) (H : Finset (Fin m.dirs)) (d : ℕ) :
    ((m.pivotCrossings H).filter fun z => d ≤ m.X.k (m.X.owner z.2)).card =
      m.X.crossings H d := by
  have eq : ((m.pivotCrossings H).filter fun z => d ≤ m.X.k (m.X.owner z.2)) =
      H.sigma (fun x => (m.X.positions (m.X.letter x) d).filter fun p => m.X.other x p ∉ H) := by
    ext ⟨x,p⟩
    simp only [pivotCrossings,Diagram.positions,mem_sigma,mem_filter]
    exact ⟨fun ⟨⟨hx,ho,hr⟩,hd⟩ => ⟨hx,⟨ho,hd⟩,hr⟩,
      fun ⟨hx,⟨ho,hd⟩,hr⟩ => ⟨⟨hx,ho,hr⟩,hd⟩⟩
  rw [eq,card_sigma]
  rfl

/-- A weight-preserving bijection restricts to every multiplicity level. -/
theorem level_card {A B : Type*} {S : Finset A} {T : Finset B}
    (e : ↥S ≃ ↥T) (f : A → ℕ) (g : B → ℕ)
    (pres : ∀ x : S, f x.val = g (e x).val) (d : ℕ) :
    (S.filter fun x => d ≤ f x).card = (T.filter fun y => d ≤ g y).card := by
  refine card_bij (fun x hx => (e ⟨x,(mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
  · intro x hx
    let a : S := ⟨x,(mem_filter.mp hx).1⟩
    exact mem_filter.mpr ⟨(e a).property,(mem_filter.mp hx).2.trans_eq (pres a)⟩
  · intro x hx y hy he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro y hy
    obtain ⟨a,ha⟩ := e.surjective ⟨y,(mem_filter.mp hy).1⟩
    have hd : d ≤ f a.val := by
      rw [pres,ha]
      exact (mem_filter.mp hy).2
    exact ⟨a.val,mem_filter.mpr ⟨a.property,hd⟩,congrArg Subtype.val ha⟩

/-- The retained letters and the new connecting letter, with their
occurrences and the number of copies of each owning face. -/
structure PivotCounts (m n : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs)) where
  /-- The correspondence between generator labels before and after the pivot. -/
  relabel : Fin m.letters ≃ Fin n.letters
  /-- The occurrence correspondence for a generator other than the pivot. -/
  old : ∀ a, a ≠ m.X.letter i → ↥(n.X.occ (relabel a)) ≃ ↥(m.X.occ a)
  /-- Identify the new occurrences of the pivot generator with the old cut crossings. -/
  pivot : ↥(n.X.occ (relabel (m.X.letter i))) ≃ ↥(m.pivotCrossings H)
  old_copies : ∀ a ha p,
    n.X.k (n.X.owner p.val) = m.X.k (m.X.owner (old a ha p).val)
  pivot_copies : ∀ p,
    n.X.k (n.X.owner p.val) = m.X.k (m.X.owner (pivot p).val.2)

namespace PivotCounts
variable {m n : Model.{u}} {i : Fin m.dirs} {H : Finset (Fin m.dirs)}
  (w : PivotCounts m n i H)

include w

theorem height_le : n.height ≤ m.height := by
  apply Finset.sup_le
  intro j _
  obtain ⟨p,rfl⟩ := n.W.nonempty j
  obtain ⟨a,ha⟩ := w.relabel.surjective (n.X.letter (n.W.start p))
  have hp := (n.W.occurs _ p).mpr ha.symm
  by_cases he : a = m.X.letter i
  · subst a
    exact (w.pivot_copies ⟨p,hp⟩).trans_le (m.bound _)
  · exact (w.old_copies a he ⟨p,hp⟩).trans_le (m.bound _)

theorem old_card (a : Fin m.letters) (ha : a ≠ m.X.letter i) (d : ℕ) :
    (n.X.positions (w.relabel a) d).card = (m.X.positions a d).card :=
  level_card (w.old a ha) (fun p => n.X.k (n.X.owner p))
    (fun p => m.X.k (m.X.owner p)) (w.old_copies a ha) d

theorem pivot_card (d : ℕ) :
    (n.X.positions (w.relabel (m.X.letter i)) d).card = m.X.crossings H d :=
  (level_card w.pivot (fun p => n.X.k (n.X.owner p))
    (fun z => m.X.k (m.X.owner z.2)) w.pivot_copies d).trans (m.pivotCrossings_card H d)

theorem sum_other (d : ℕ) (g : ℕ → ℕ) :
    (∑ b ∈ univ.erase (w.relabel (m.X.letter i)), g (n.X.positions b d).card) =
      ∑ a ∈ univ.erase (m.X.letter i), g (m.X.positions a d).card := by
  symm
  refine sum_bij (fun a _ => w.relabel a) ?_ ?_ ?_ ?_
  · exact fun a ha => mem_erase.mpr
      ⟨w.relabel.injective.ne (mem_erase.mp ha).1,mem_univ _⟩
  · exact fun _ _ _ _ he => w.relabel.injective he
  · intro b hb
    obtain ⟨a,rfl⟩ := w.relabel.surjective b
    have hne : a ≠ m.X.letter i := fun he => (mem_erase.mp hb).1 (congrArg w.relabel he)
    exact ⟨a,mem_erase.mpr ⟨hne,mem_univ _⟩,rfl⟩
  · exact fun a ha => congrArg g (w.old_card a (mem_erase.mp ha).1 d).symm

theorem profile_eq : n.complexity = moveProfile m.X H i := by
  funext d
  rw [complexity,profile_at n.X (w.relabel (m.X.letter i)),w.pivot_card]
  exact Prod.ext (congrArg (m.X.crossings H d + ·) (w.sum_other d id))
    (congrArg (present (m.X.crossings H d) + ·) (w.sum_other d present))

theorem counts : n.height ≤ m.height ∧ n.complexity = moveProfile m.X H i :=
  ⟨w.height_le,w.profile_eq⟩

end PivotCounts
end WhiteheadDirect.Model
