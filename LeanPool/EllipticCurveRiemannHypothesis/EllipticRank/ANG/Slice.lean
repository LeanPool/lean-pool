/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Sector

/-! # Slicing sectors by faces -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set
variable {ι : Type} [Fintype ι]

/-- A proper split of k by a face. -/
structure Split (k : Sector ι) (f : Face ι) where
  /-- The sector forming the part of `k` on the side of the face `f`. -/
  l : Sector ι
  /-- The sector forming the part of `k` on the side of the opposite face `-f`. -/
  r : Sector ι
  ne : f ≠ 0
  left : (l : Set (Slope ι)) = k.carrier ∩ side f
  right : (r : Set (Slope ι)) = k.carrier ∩ side (-f)

/-- Splitting alternatives. -/
inductive Slice (k : Sector ι) (f : Face ι) where
  | all (h : k.carrier ⊆ side f)
  | none (ne : f ≠ 0) (h : k.carrier ⊆ side (-f))
  | split (s : Split k f)

variable {k : Sector ι} {f : Face ι}

omit [Fintype ι] in
lemma mem_side_neg (s : Slope ι) : s ∈ side (-f) ↔ 0 ≤ f (dir s) := by simp [side]

lemma reg (k : Sector ι) : closure (interior k.carrier) = k.carrier := by
  exact (k.convex.closure_interior_eq_closure_of_nonempty_interior k.solid).trans
    k.compact.isClosed.closure_eq

lemma thick (h : ¬ k.carrier ⊆ side (-f)) :
    ∃ l : Sector ι, l.carrier = k.carrier ∩ side f := by
  refine ⟨⟨_,k.poly.inter (.side f), k.compact.inter_right (Poly.side f).isClosed, ?_⟩, rfl⟩
  have : ¬ interior k.carrier ⊆ side (-f) :=
    fun s => h (reg k ▸ closure_minimal s (Poly.side _).isClosed)
  obtain ⟨x,m,j⟩ := not_subset.mp this
  rw [interior_inter]
  exact ⟨x,m, interior_maximal (t := {z | f (dir z) < 0})
    (by simp +contextual only [side, ofPred_subset_ofPred]; exact fun _ h => le_of_lt h)
    (isOpen_lt (show Continuous (fun z => f (dir z)) by fun_prop) continuous_const)
    (not_le.mp (mt (mem_side_neg _).mpr j))⟩

instance (k : Sector ι) (f : Face ι) : Nonempty (Slice k f) := by
  by_cases h : k.carrier ⊆ side f
  · exact ⟨.all h⟩
  have ne : f ≠ 0 := by
    rintro rfl
    exact h fun _ _ => by simp [side]
  by_cases j : k.carrier ⊆ side (-f)
  · exact ⟨.none ne j⟩
  obtain ⟨l,hl⟩ := thick j
  obtain ⟨r,hr⟩ := thick (k := k) (f := -f) (by simpa)
  exact ⟨.split ⟨l,r,ne,hl,hr⟩⟩

/-- A chosen element of `Slice k f`, obtained from `Classical.ofNonempty`. -/
def slice (k : Sector ι) (f : Face ι) : Slice k f := Classical.ofNonempty

namespace Split
variable (s : Split k f)

lemma l_le : s.l ≤ k := fun _ h => (s.left.subset h).1
lemma r_le : s.r ≤ k := fun _ h => (s.right.subset h).1
lemma low : s.l.carrier ⊆ side f := fun _ h => (s.left.subset h).2
lemma high : s.r.carrier ⊆ side (-f) := fun _ h => (s.right.subset h).2

end Split
end OAI.NumberTheory.EllipticRank.ANG
