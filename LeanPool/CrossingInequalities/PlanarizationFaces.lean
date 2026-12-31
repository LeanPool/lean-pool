/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

public import LeanPool.CrossingInequalities.Planarization

import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Following a face of a planarization

Along a side bounded by two transverse crossings, the preceding and following segments of
the face continue across the two ends of the side. If they go to the same original
vertex, the opposite face cannot be triangular. This restriction propagates along strips
of quadrilaterals. All hypotheses are local, so the results also apply inside a drawing
that still contains contacts elsewhere.

For a finite map we also sum over all darts along a face. Counting each face only once
then gives a global bound from a uniform lower bound on these sums.

## References

* Compare the wedge-neighbour argument in E. Ackerman, *On topological graphs with at
  most four crossings per edge*, Comput. Geom. **85** (2019), 101574,
  [arXiv:1509.01932v2](https://arxiv.org/abs/1509.01932v2), Observation 2.3.
  Here the common endpoint condition allows independent edges to meet more than once.
-/

public section

open Equiv Function TauCeti

namespace PaperLib.SimpleGraph.Planarization

variable {V D : Type*} (P : Planarization V D)

-- Read a face in order, writing B for the previous dart and R for reversal.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original

/-- At a transverse crossing the strand continues opposite its incoming direction. -/
abbrev Transverse (d : D) : Prop := ¬ O d ∧ S d = P.rot (P.rot d)

/-- An inner segment has neither endpoint at an original vertex. -/
abbrev Inner (d : D) : Prop := ¬ O d ∧ ¬ O (F d)

/-- An inner segment with transverse crossings at both ends. -/
abbrev TransverseSide (d : D) : Prop := P.Transverse d ∧ P.Transverse (R d)

/-- The segments on either side of `d` along the face go to the same original vertex. -/
abbrev Converge (d : D) : Prop := P.tail (B d) = P.tail (R (F d))

/-- Rotation preserves the distinction between original vertices and cuts. -/
theorem original_turn (d : D) : O (P.rot d) ↔ O d := by
  refine ⟨fun h ↦ ?_, P.original_rot d⟩
  by_contra hn
  have ht := P.original_rot _ (P.original_rot _ (P.original_rot _ h))
  rw [P.rot_four d hn] at ht
  exact hn ht

/-- The next dart along the face starts where this one ends. -/
theorem original_face (d : D) : O (F d) ↔ O (R d) :=
  P.original_turn (R d)

/-- Reversing the previous dart and rotating it recovers the current dart. -/
theorem rev_back (d : D) : P.rot (R (B d)) = d := P.face.apply_symm_apply d

/-- Transversality depends only on the crossing, independently of the incident dart. -/
theorem transverse_turn {d : D} (h : P.Transverse d) : P.Transverse (P.rot d) := by
  have hn := mt (P.original_turn d).mp h.left
  refine ⟨hn, ?_⟩
  rcases P.strand_rot _ hn with he | he | he
  · exact (P.rot_ne d h.left (P.strand.injective (he.trans h.right.symm))).elim
  · exact he
  · rw [P.rot_four d h.left] at he
    have hs := P.strand_strand (P.rot d)
    rw [he, h.right] at hs
    exact (P.rot_ne d h.left (P.rot.injective hs)).elim

private lemma face_rev (d : D) : F (R d) = P.rot d := by
  rw [face, Perm.mul_apply, P.rev_rev]

/-- Following the face backwards on the other side of the previous segment continues
straight through the initial crossing. -/
theorem turn_twice {d : D} (h : P.Transverse d) : B (R (B d)) = R (S d) := by
  rw [P.face.symm_apply_eq, P.face_rev, h.right]
  apply P.rot.injective
  rw [P.rev_back, P.rot_four d h.left]

/-- Following the face forwards on the other side of the next segment continues
straight through the terminal crossing. -/
theorem forward_twice {d : D} (h : P.Transverse (R d)) : F (R (F d)) = S (R d) :=
  (P.face_rev (F d)).trans h.right.symm

/-- At a transverse crossing, going back one side on the opposite face recovers
the reversal of the next dart on the adjacent face. -/
theorem prev_strand {d : D} (h : P.Transverse d) : B (S d) = R (F (R d)) := by
  apply P.face.injective
  rw [P.face.apply_symm_apply, P.forward_twice (d := R d) (by rwa [P.rev_rev]), P.rev_rev]

/-- At the base of a triangle with an original apex the two other sides converge. -/
theorem converge_of_apex {d : D} (hc : F (F d) = B d) (ho : O (F (F d))) :
    P.Converge d := by
  rw [Converge, ← hc]
  exact P.tail_rot _ ((P.original_face _).mp ho)

/-- Both directions along a strand start at the same cut. -/
theorem not_original_strand (d : D) (h : ¬ O d) : ¬ O (S d) :=
  fun hc ↦ h (P.strand.injective hc)

/-- A transverse crossing costs one unit of the crossing budget. -/
theorem depth_step {d : D} (h : P.Transverse d) : P.depth (R (S d)) < P.depth d :=
  P.depth_lt d h.left (fun he ↦ h.left (h.right.trans he))

/-- At a crossing, the next dart in the rotation continues along the previous segment. -/
theorem strand_turn {d : D} (h : P.Transverse d) : S (P.rot d) = R (B d) := by
  apply P.rot.injective
  rw [(P.transverse_turn h).right, P.rot_four d h.left, P.rev_back]

/-- Read convergence on the opposite face in terms of the two adjacent darts on this face. -/
private lemma converge_reverse {d : D} (hi : P.TransverseSide d) :
    P.Converge (R d) ↔ P.tail (F d) = P.tail (R (B d)) := by
  obtain ⟨hl, hr⟩ := hi
  have ht := P.tail_strand _ (P.not_original_strand _ (P.transverse_turn hr).left)
  rw [P.strand_strand, P.strand_turn hr, P.rev_rev] at ht
  rw [Converge, ← ht, P.face_rev, ← P.strand_turn hl, P.tail_strand _ (P.transverse_turn hl).left]
  rfl

/-- Two consecutive, distinct darts at a vertex or transverse crossing have distinct
far endpoints. -/
theorem distinct_ends {d : D} (hl : P.rot d ≠ d) (ha : ¬ O d → P.Transverse d) :
    P.tail (R d) ≠ P.tail (R (P.rot d)) := by
  by_cases ho : O d
  · intro h
    exact hl (P.simple _ _ ho (P.original_rot d ho) (P.tail_rot d ho).symm h).symm
  · have hn := P.transverse_turn (ha ho)
    have hs := P.transverse_turn hn
    rw [← P.tail_strand d ho, ← P.tail_strand _ hn.left, (ha ho).right, hn.right]
    exact P.tail_ne_rot _ hs.left

/-- Two sides that meet at the apex of a triangle do not have a common endpoint beyond
its base. At an original apex this is simplicity of the graph. At a crossing it follows
from the four distinct endpoint labels. -/
theorem triangle_diverges {d : D} (hi : P.TransverseSide d) (ht : F (F (F d)) = d)
    (ha : ¬ O (R (F d)) → P.Transverse (R (F d))) : ¬ P.Converge (R d) := by
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  have hrev := hi.right
  -- An immediate reversal at the apex would close a walk along a strand, contradicting
  -- the strict decrease in rank.
  have hl : P.rot (R (F d)) ≠ R (F d) := by
    intro he
    have he' : F (F d) = R (F d) := he
    have hs := P.rank_lt _ hrev.left
    rw [he', P.forward_twice hrev] at ht
    rw [ht] at hs
    exact lt_irrefl _ hs
  rw [P.converge_reverse hi, hb]
  have h := P.distinct_ends hl ha
  rw [P.rev_rev] at h
  exact h

/-- In a quadrilateral the same two segments flank opposite sides. -/
theorem quad_converges {d : D} (hi : P.TransverseSide d) (hq : F (F (F (F d))) = d)
    (hc : P.Converge (R d)) : P.Converge (F (F d)) := by
  have hb : B d = F (F (F d)) := P.face.symm_apply_eq.mpr hq.symm
  rw [P.converge_reverse hi, hb] at hc
  rwa [Converge, P.face.symm_apply_apply]

/-! ### Sums around a face -/

variable [Fintype D] {M : Type*} [AddCommMonoid M]
variable {P} {d e : D}

open Classical in
/-- The darts on the same face as a given dart. -/
noncomputable abbrev boundary (P : Planarization V D) (d : D) : Finset D :=
  Finset.univ.filter (P.face.SameCycle d)

/-- Total of a function over the corners of a face. -/
noncomputable abbrev total (P : Planarization V D) (f : D → M) (d : D) : M :=
  ∑ x ∈ boundary P d, f x

/-- The face boundary is a cycle of the face permutation. -/
theorem mem_boundary : e ∈ boundary P d ↔ P.face.SameCycle d e := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The starting dart belongs to its face. -/
theorem boundary_self (P : Planarization V D) (d : D) : d ∈ boundary P d :=
  mem_boundary.mpr (Perm.SameCycle.refl _ _)

/-- A change of starting dart preserves the face boundary. -/
private lemma boundary_eq (he : e ∈ boundary P d) : boundary P e = boundary P d := by
  have hc := mem_boundary.mp he
  ext x
  rw [mem_boundary, mem_boundary]
  exact ⟨hc.trans, hc.symm.trans⟩

/-- A change of starting dart preserves the sum along a face. -/
theorem total_same (f : D → M) (he : e ∈ boundary P d) : total P f e = total P f d :=
  congrArg (fun s : Finset D ↦ ∑ x ∈ s, f x) (boundary_eq he)

/-- Compute a face sum by following the face for one period. -/
theorem total_range (f : D → M) (d : D) :
    total P f d = ∑ i ∈ Finset.range (minimalPeriod F d), f ((F ^ i) d) := by
  classical
  exact (P.face.sum_range_minimalPeriod f d).symm

/-- The length of a face is the period of any dart along it. -/
theorem card_boundary (d : D) : (boundary P d).card = minimalPeriod F d := by
  have he : (boundary P d : Set D) = {x | P.face.SameCycle d x} :=
    Set.ext fun _ ↦ mem_boundary
  rw [← Set.ncard_coe_finset, he, Perm.ncard_setOf_sameCycle]

/-- The next dart stays on the same face. -/
theorem mem_next (he : e ∈ boundary P d) : F e ∈ boundary P d :=
  mem_boundary.mpr (mem_boundary.mp he).apply_right

/-- The previous dart stays on the same face. -/
theorem mem_prev (he : e ∈ boundary P d) : B e ∈ boundary P d := by
  rw [mem_boundary, Perm.sameCycle_symm_apply_right]
  exact mem_boundary.mp he

/-- Shifting every term one step forward preserves the sum around the face. -/
theorem total_shift (f : D → M) (d : D) : total P (fun x ↦ f (F x)) d = total P f d := by
  refine Finset.sum_equiv P.face (fun _ ↦ ?_) (fun _ _ ↦ rfl)
  rw [mem_boundary, mem_boundary, Perm.sameCycle_apply_right]

/-- Shifting every term one step backward preserves the sum around the face. -/
theorem total_shift_prev (f : D → M) (d : D) :
    total P (fun x ↦ f (B x)) d = total P f d := by
  rw [← total_shift (P := P) (fun x ↦ f (B x)) d]
  simp only [Equiv.symm_apply_apply]

/-- A lower bound for the sum on each face gives a lower bound for the sum over all darts. -/
theorem mul_orbitCount_le_sum (P : Planarization V D) {A : Type*}
    [NonAssocSemiring A] [Preorder A] [AddLeftMono A] {f : D → A} {k : A}
    (h : ∀ d, k ≤ P.total f d) : k * (orbitCount P.face : A) ≤ ∑ d, f d := by
  let := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid P.face))
  rw [← P.face.sum_quotient_sameCycle_sum_range f, orbitCount_def, Nat.card_eq_fintype_card,
    ← nsmul_eq_mul', ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← total_range]
  exact h q.out

end PaperLib.SimpleGraph.Planarization
