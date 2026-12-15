/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Data.Set.Finite.List
public import LeanPool.BellmanForest.Standard.Covers
public import LeanPool.BellmanForest.Standard.Crossing

/-!
# Standard polygons

Among the lists of contact points that cover every rotation, a shortest one
with the fewest points is *standard*: no point lies in the hull of the others,
and no two nonadjacent segments cross properly. Deleting a point inside the
hull of the others keeps the cover and does not lengthen the polygon;
uncrossing keeps the points and strictly shortens it.
-/

@[expose] public section


namespace BellmanForest

theorem chordLength_append_cons : ∀ (front : List ℂ) (point : ℂ) (back : List ℂ),
    chordLength (front ++ point :: back) =
      chordLength (front ++ [point]) + chordLength (point :: back)
  | [], _, _ => by simp [chordLength]
  | [_], _, _ => by simp [chordLength]
  | first :: second :: front, point, back => by
    have split := chordLength_append_cons (second :: front) point back
    simp only [List.cons_append, chordLength] at split ⊢
    linarith

theorem chordLength_concat (front : List ℂ) (last point : ℂ) :
    chordLength (front ++ [last, point]) = chordLength (front ++ [last]) + dist last point := by
  simpa [chordLength] using chordLength_append_cons front last [point]

theorem chordLength_reverse : ∀ points : List ℂ, chordLength points.reverse = chordLength points
  | [] | [_] => rfl
  | first :: second :: rest => by
    have shorter := chordLength_reverse (second :: rest)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at shorter ⊢
    rw [chordLength_concat, shorter, chordLength, dist_comm]
    ring

/-- Uncrossing `DE` and `FG` trades their lengths for those of `DF` and `EG`. -/
theorem chordLength_uncross (front middle back : List ℂ) (D E F G : ℂ) :
    chordLength (front ++ D :: F :: (middle.reverse ++ E :: G :: back)) + dist D E + dist F G =
      chordLength (front ++ D :: E :: (middle ++ F :: G :: back)) + dist D F + dist E G := by
  have reversed := chordLength_reverse (E :: (middle ++ [F]))
  have new_split := chordLength_append_cons (F :: middle.reverse) E (G :: back)
  have old_split := chordLength_append_cons (E :: middle) F (G :: back)
  simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.cons_append] at reversed new_split old_split
  rw [chordLength_append_cons front D, chordLength_append_cons front D (E :: _)]
  simp only [chordLength] at new_split old_split ⊢
  rw [new_split, old_split, reversed]
  ring

/-- Deleting a point does not lengthen the polygon. -/
theorem chordLength_delete_le (front back : List ℂ) (point : ℂ) :
    chordLength (front ++ back) ≤ chordLength (front ++ point :: back) := by
  rcases List.eq_nil_or_concat front with rfl | ⟨initial, last, rfl⟩
  · cases back with
    | nil => simp [chordLength]
    | cons next rest =>
      simp [chordLength]
  · simp only [List.concat_eq_append]
    cases back with
    | nil =>
      simp [chordLength_concat]
    | cons next rest =>
      have around := dist_triangle last point next
      have old := chordLength_append_cons (initial ++ [last]) point (next :: rest)
      have new := chordLength_append_cons initial last (next :: rest)
      have old_front := chordLength_concat initial last point
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        chordLength] at old new old_front ⊢
      rw [old, new, old_front]
      linarith

/-- No point lies in the hull of the others. -/
def Extreme (points : List ℂ) : Prop :=
  ∀ front point back, points = front ++ point :: back →
    point ∉ convexHull ℝ {other | other ∈ front ++ back}

/-- No two nonadjacent segments cross properly. -/
def Uncrossed (points : List ℂ) : Prop :=
  ∀ front D E middle F G back, points = front ++ D :: E :: (middle ++ F :: G :: back) →
    ¬ ProperCross D E F G

theorem pairing_isLinearMap (vector : ℤ × ℤ) : IsLinearMap ℝ (pairing vector) :=
  ⟨fun first second => by simp only [pairing, Complex.add_re, Complex.add_im]; ring,
    fun scale point => by simp only [pairing, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩

/-- A linear functional is bounded on a hull by its bound on the generators. -/
theorem pairing_le_of_mem_convexHull {vector : ℤ × ℤ} {points : Set ℂ} {bound : ℝ} {point : ℂ}
    (inside : point ∈ convexHull ℝ points) (bounded : ∀ other ∈ points, pairing vector other ≤
        bound) :
    pairing vector point ≤ bound :=
  convexHull_min (fun other member => show other ∈ {target | pairing vector target ≤ bound} from
    bounded other member) (convex_halfSpace_le (pairing_isLinearMap vector) bound) inside

namespace RotationTree

variable {tree : RotationTree}

theorem Covers.mono {points other : List ℂ} (covers : tree.Covers points)
    (subset : ∀ point ∈ points, point ∈ other) : tree.Covers other := by
  intro rotation rotation_valid
  obtain ⟨chosen, chosen_mem, reached⟩ := covers rotation rotation_valid
  exact ⟨chosen, fun edge edge_valid => subset _ (chosen_mem edge edge_valid), reached⟩

/-- A point in the hull of the others is never needed as a contact. -/
theorem Covers.delete {front back : List ℂ} {point : ℂ}
    (covers : tree.Covers (front ++ point :: back))
    (inside : point ∈ convexHull ℝ {other | other ∈ front ++ back}) :
    tree.Covers (front ++ back) := by
  have nonempty : (front ++ back).toFinset.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty, List.toFinset_eq_empty_iff] at empty
    simp [empty] at inside
  intro rotation rotation_valid
  obtain ⟨chosen, chosen_mem, reached⟩ := covers rotation rotation_valid
  have best : ∀ edge, ∃ replacement ∈ front ++ back,
      pairing (tree.contactOf (rotation, edge)) point ≤
        pairing (tree.contactOf (rotation, edge)) replacement := by
    intro edge
    obtain ⟨replacement, member, largest⟩ :=
      (front ++ back).toFinset.exists_max_image (pairing (tree.contactOf (rotation, edge))) nonempty
    refine ⟨replacement, List.mem_toFinset.mp member, pairing_le_of_mem_convexHull inside ?_⟩
    exact fun other other_mem => largest other (List.mem_toFinset.mpr other_mem)
  choose replacement replacement_mem improves using best
  classical
  refine ⟨fun edge => if chosen edge = point then replacement edge else chosen edge,
    fun edge edge_valid => ?_, reached.trans (Finset.sum_le_sum fun edge _ => ?_)⟩
  · dsimp only
    split_ifs with is_point
    · exact replacement_mem edge
    · have := chosen_mem edge edge_valid
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
  · dsimp only
    split_ifs with is_point
    · rw [is_point]; exact improves edge
    · exact le_rfl

/-- Some list covering every rotation is standard and no longer than a given
covering list. -/
theorem exists_standard {points : List ℂ} (covers : tree.Covers points) :
    ∃ standard, tree.Covers standard ∧ chordLength standard ≤ chordLength points ∧
      Extreme standard ∧ Uncrossed standard := by
  let candidates : Set (List ℂ) :=
    {list | (∀ point ∈ list, point ∈ points) ∧ list.length ≤ points.length ∧ tree.Covers list}
  have finite : candidates.Finite := by
    have : Finite {point // point ∈ points} := (List.finite_toSet points).to_subtype
    refine ((List.finite_length_le {point // point ∈ points} points.length).image
      (List.map Subtype.val)).subset ?_
    rintro list ⟨members, short, _⟩
    lift list to List {point // point ∈ points} using members
    exact ⟨list, by simpa using short, rfl⟩
  obtain ⟨least, ⟨least_members, least_short, least_covers⟩, minimal⟩ :=
    Set.exists_min_image candidates (fun list => toLex (chordLength list, list.length)) finite
      ⟨points, fun _ member => member, le_rfl, covers⟩
  have beats : ∀ list ∈ candidates, chordLength list < chordLength least ∨
      (chordLength list ≤ chordLength least ∧ list.length < least.length) → False := by
    intro list member better
    have := minimal list member
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases better with shorter | ⟨no_longer, fewer⟩ <;> rcases this with longer | ⟨same, more⟩
    · linarith
    · linarith
    · linarith
    · omega
  refine ⟨least, least_covers, ?_, ?_, ?_⟩
  · have := minimal points ⟨fun _ member => member, le_rfl, covers⟩
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with shorter | ⟨same, _⟩
    · exact shorter.le
    · exact same.le
  · rintro front point back rfl inside
    refine beats (front ++ back) ⟨fun other member => least_members other ?_, ?_,
      least_covers.delete inside⟩ (Or.inr ⟨chordLength_delete_le front back point, ?_⟩)
    · simp only [List.mem_append, List.mem_cons] at member ⊢
      tauto
    · simp only [List.length_append, List.length_cons] at least_short ⊢
      omega
    · simp
  · rintro front D E middle F G back rfl crossing
    have shorter := chordLength_uncross front middle back D E F G
    have gain := crossing.dist_lt
    refine beats (front ++ D :: F :: (middle.reverse ++ E :: G :: back))
      ⟨fun other member => least_members other ?_, ?_, least_covers.mono fun other member => ?_⟩
      (Or.inl (by linarith))
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at member ⊢
      tauto
    · simp only [List.length_append, List.length_cons, List.length_reverse] at least_short ⊢
      omega
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at member ⊢
      tauto

end RotationTree

end BellmanForest
