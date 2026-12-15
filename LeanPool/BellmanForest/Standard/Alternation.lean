/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Convex

/-!
# Paths with alternating ends cross

Label the points of a counterclockwise list by their positions. Two chords
whose labels interleave cross properly. Two disjoint paths, one joining `a`
to `c` and the other `b` to `d` with `a, b, c, d` interleaved, have a pair of
interleaved segments: walk the first path until a segment separates `b` from
`d`, then walk the second path across that segment.
-/

@[expose] public section


namespace BellmanForest

/-- `point` lies strictly between the labels `first` and `second`. -/
def Separates (first second point : ℕ) : Prop :=
  min first second < point ∧ point < max first second

/-- The chord `first second` separates `third` from `fourth`. -/
def Interleave (first second third fourth : ℕ) : Prop :=
  first ≠ third ∧ first ≠ fourth ∧ second ≠ third ∧ second ≠ fourth ∧
    (Separates first second third ↔ ¬ Separates first second fourth)

/-- `first` is immediately followed by `second` in `list`. -/
def Adjacent {α : Type*} (list : List α) (first second : α) : Prop :=
  ∃ front back, list = front ++ first :: second :: back

theorem Adjacent.cons {α : Type*} {list : List α} {first second : α} (head : α)
    (adjacent : Adjacent list first second) : Adjacent (head :: list) first second := by
  obtain ⟨front, back, rfl⟩ := adjacent
  exact ⟨head :: front, back, rfl⟩

/-- A path from one side of a chord to the other has a segment across it. -/
theorem exists_interleave_of_sides {first second : ℕ} :
    ∀ (head : ℕ) (inner : List ℕ) (last : ℕ),
      (∀ point ∈ head :: (inner ++ [last]), point ≠ first ∧ point ≠ second) →
      (Separates first second head ↔ ¬ Separates first second last) →
      ∃ third fourth, Adjacent (head :: (inner ++ [last])) third fourth ∧
        Interleave first second third fourth
  | head, [], last, avoid, sides => by
    obtain ⟨head_first, head_second⟩ := avoid head (by simp)
    obtain ⟨last_first, last_second⟩ := avoid last (by simp)
    exact ⟨head, last, ⟨[], [], rfl⟩, head_first.symm, last_first.symm, head_second.symm,
      last_second.symm, sides⟩
  | head, next :: inner, last, avoid, sides => by
    obtain ⟨head_first, head_second⟩ := avoid head (by simp)
    obtain ⟨next_first, next_second⟩ := avoid next (by simp)
    by_cases crossing : Separates first second head ↔ ¬ Separates first second next
    · exact ⟨head, next, ⟨[], inner ++ [last], rfl⟩, head_first.symm, next_first.symm,
        head_second.symm, next_second.symm, crossing⟩
    · obtain ⟨third, fourth, adjacent, interleave⟩ := exists_interleave_of_sides next inner last
        (fun point member => avoid point (List.mem_cons_of_mem _ member)) (by tauto)
      exact ⟨third, fourth, adjacent.cons head, interleave⟩

/-- Two disjoint paths with interleaved ends have interleaved segments. -/
theorem exists_interleave_of_paths (second : ℕ) (inner₂ : List ℕ) (fourth : ℕ) :
    ∀ (first : ℕ) (inner₁ : List ℕ) (third : ℕ),
      (∀ point ∈ first :: (inner₁ ++ [third]), ∀ other ∈ second :: (inner₂ ++ [fourth]),
        point ≠ other) →
      Interleave first third second fourth →
      ∃ start finish start' finish', Adjacent (first :: (inner₁ ++ [third])) start finish ∧
        Adjacent (second :: (inner₂ ++ [fourth])) start' finish' ∧
          Interleave start finish start' finish'
  | first, [], third, disjoint, interleave => by
    obtain ⟨start', finish', adjacent, crossing⟩ := exists_interleave_of_sides second inner₂ fourth
      (fun point member => ⟨(disjoint first (by simp) point member).symm,
        (disjoint third (by simp) point member).symm⟩) interleave.2.2.2.2
    exact ⟨first, third, start', finish', ⟨[], [], rfl⟩, adjacent, crossing⟩
  | first, next :: inner₁, third, disjoint, interleave => by
    by_cases direct : Interleave first next second fourth
    · obtain ⟨start', finish', adjacent, crossing⟩ :=
        exists_interleave_of_sides second inner₂ fourth
          (fun point member => ⟨(disjoint first (by simp) point member).symm,
            (disjoint next (by simp) point member).symm⟩) direct.2.2.2.2
      exact ⟨first, next, start', finish', ⟨[], inner₁ ++ [third], rfl⟩, adjacent, crossing⟩
    · have next_second := disjoint next (by simp) second (by simp)
      have next_fourth := disjoint next (by simp) fourth (by simp)
      have moved : Interleave next third second fourth := by
        simp only [Interleave, Separates] at interleave direct ⊢
        omega
      obtain ⟨start, finish, start', finish', adjacent, adjacent', crossing⟩ :=
        exists_interleave_of_paths second inner₂ fourth next inner₁ third
          (fun point member => disjoint point (List.mem_cons_of_mem _ member)) moved
      exact ⟨start, finish, start', finish', adjacent.cons first, adjacent', crossing⟩

theorem orient_swap_first (first second third : ℂ) :
    orient second first third = -orient first second third := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem ProperCross.swap_first {D E F G : ℂ} (crossing : ProperCross D E F G) :
    ProperCross E D F G := by
  obtain ⟨first, second⟩ := crossing
  refine ⟨?_, ?_⟩
  · rw [orient_swap_first D E F, orient_swap_first D E G, neg_mul_neg]; exact first
  · rw [mul_comm]; exact second

theorem ProperCross.swap_pairs {D E F G : ℂ} (crossing : ProperCross D E F G) :
    ProperCross F G D E :=
  ⟨crossing.2, crossing.1⟩

theorem ProperCross.swap_second {D E F G : ℂ} (crossing : ProperCross D E F G) :
    ProperCross D E G F :=
  crossing.swap_pairs.swap_first.swap_pairs

/-- In a counterclockwise list, chords with interleaved positions cross. -/
theorem ConvexCCW.properCross {points : List ℂ} (convex : ConvexCCW points) {first second third
    fourth : ℕ} (first_lt : first < second) (second_lt : second < third)
    (third_lt : third < fourth) (fourth_lt : fourth < points.length) :
    ProperCross points[first] points[third] points[second] points[fourth] := by
  have first_second_third := convex first_lt second_lt (by omega)
  have first_third_fourth := convex (first_lt.trans second_lt) third_lt fourth_lt
  have first_second_fourth := convex first_lt (second_lt.trans third_lt) fourth_lt
  have second_third_fourth := convex second_lt third_lt fourth_lt
  refine ⟨?_, ?_⟩
  · rw [orient_swap]; nlinarith
  · rw [orient_cyclic, orient_swap points[second]]; nlinarith

theorem ConvexCCW.properCross_of_interleave {points : List ℂ} (convex : ConvexCCW points)
    {first second third fourth : ℕ} (interleave : Interleave first second third fourth)
    (first_lt : first < points.length) (second_lt : second < points.length)
    (third_lt : third < points.length) (fourth_lt : fourth < points.length) :
    ProperCross points[first] points[second] points[third] points[fourth] := by
  obtain ⟨first_third, first_fourth, second_third, second_fourth, sides⟩ := interleave
  simp only [Separates] at sides
  rcases lt_trichotomy first second with less | same | more
  · rcases lt_trichotomy third fourth with less' | same' | more'
    · rcases lt_or_gt_of_ne first_third with before | after
      · have : third < second ∧ second < fourth := by omega
        exact convex.properCross before this.1 this.2 fourth_lt
      · have : first < fourth ∧ second > fourth := by omega
        exact (convex.properCross after this.1 this.2 second_lt).swap_pairs
    · subst same'; omega
    · rcases lt_or_gt_of_ne first_fourth with before | after
      · have : fourth < second ∧ second < third := by omega
        exact (convex.properCross before this.1 this.2 third_lt).swap_second
      · have : first < third ∧ second > third := by omega
        exact (convex.properCross after this.1 this.2 second_lt).swap_pairs.swap_second
  · subst same; omega
  · rcases lt_trichotomy third fourth with less' | same' | more'
    · rcases lt_or_gt_of_ne second_third with before | after
      · have : third < first ∧ first < fourth := by omega
        exact (convex.properCross before this.1 this.2 fourth_lt).swap_first
      · have : second < fourth ∧ first > fourth := by omega
        exact (convex.properCross after this.1 this.2 first_lt).swap_pairs.swap_first
    · subst same'; omega
    · rcases lt_or_gt_of_ne second_fourth with before | after
      · have : fourth < first ∧ first < third := by omega
        exact (convex.properCross before this.1 this.2 third_lt).swap_first.swap_second
      · have : second < third ∧ first > third := by omega
        exact (convex.properCross after this.1 this.2 first_lt).swap_pairs.swap_first.swap_second

theorem Adjacent.infix {α : Type*} {path : List α} {first second : α}
    (adjacent : Adjacent path first second) (front back : List α) :
    Adjacent (front ++ path ++ back) first second := by
  obtain ⟨inner_front, inner_back, rfl⟩ := adjacent
  exact ⟨front ++ inner_front, inner_back ++ back, by simp⟩

theorem Adjacent.of_reverse {α : Type*} {list : List α} {first second : α}
    (adjacent : Adjacent list.reverse first second) : Adjacent list second first := by
  obtain ⟨front, back, split⟩ := adjacent
  refine ⟨back.reverse, front.reverse, ?_⟩
  rw [← List.reverse_reverse list, split]
  simp

theorem Adjacent.of_map {α β : Type*} {function : α → β} {list : List α} {first second : β}
    (adjacent : Adjacent (list.map function) first second) :
    ∃ first' second', Adjacent list first' second' ∧ function first' = first ∧
      function second' = second := by
  obtain ⟨front, back, split⟩ := adjacent
  obtain ⟨front', rest', rfl, -, mapped⟩ := List.map_eq_append_iff.mp split
  obtain ⟨first', tail', rfl, first_eq, mapped'⟩ := List.map_eq_cons_iff.mp mapped
  obtain ⟨second', back', rfl, second_eq, -⟩ := List.map_eq_cons_iff.mp mapped'
  exact ⟨first', second', ⟨front', back', rfl⟩, first_eq, second_eq⟩

/-- Two distinct members of a list are joined by a stretch of it, walked
either way. -/
theorem exists_path {α : Type*} {list : List α} {start finish : α} (start_mem : start ∈ list)
    (finish_mem : finish ∈ list) (distinct : start ≠ finish) :
    ∃ inner, (∀ point ∈ start :: (inner ++ [finish]), point ∈ list) ∧
      ∀ first second, Adjacent (start :: (inner ++ [finish])) first second →
        Adjacent list first second ∨ Adjacent list second first := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem start_mem
  rcases List.mem_append.mp finish_mem with in_front | in_rest
  · obtain ⟨before, middle, rfl⟩ := List.append_of_mem in_front
    refine ⟨middle.reverse, fun point member => ?_, fun first second adjacent => Or.inr ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_reverse] at member ⊢
      tauto
    · have path : start :: (middle.reverse ++ [finish]) = (finish :: (middle ++ [start])).reverse
        := by
        simp
      rw [path] at adjacent
      simpa using adjacent.of_reverse.infix before back
  · rcases List.mem_cons.mp in_rest with same | in_back
    · exact absurd same.symm distinct
    obtain ⟨middle, after, rfl⟩ := List.append_of_mem in_back
    refine ⟨middle, fun point member => ?_, fun first second adjacent => Or.inl ?_⟩
    · simp only [List.mem_cons, List.mem_append] at member ⊢
      tauto
    · simpa using adjacent.infix front after

theorem ProperCross.of_adjacent {D E F G : ℂ} (crossing : ProperCross D E F G) {first second third
    fourth : ℂ}
    (first_pair : (first = D ∧ second = E) ∨ (first = E ∧ second = D))
    (second_pair : (third = F ∧ fourth = G) ∨ (third = G ∧ fourth = F)) :
    ProperCross third fourth first second := by
  have swapped := crossing.swap_pairs
  rcases first_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases second_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact swapped
  · exact swapped.swap_first
  · exact swapped.swap_second
  · exact swapped.swap_first.swap_second

/-- In a standard polygon, the points met from `split` on and the points met
before never alternate around the hull. -/
theorem Uncrossed.not_alternating {points ordered : List ℂ} (uncrossed : Uncrossed points)
    (distinct : points.Nodup) (perm : ordered.Perm points) (convex : ConvexCCW ordered)
    (split : ℕ) {first second third fourth : ℕ} (interleave : Interleave first third second fourth)
    (first_lt : first < ordered.length) (second_lt : second < ordered.length)
    (third_lt : third < ordered.length) (fourth_lt : fourth < ordered.length)
    (first_mem : ordered[first] ∈ points.drop split) (third_mem : ordered[third] ∈ points.drop
        split)
    (second_mem : ordered[second] ∈ points.take split)
    (fourth_mem : ordered[fourth] ∈ points.take split) : False := by
  classical
  have ordered_nodup := perm.nodup_iff.mpr distinct
  let label := fun point : ℂ => ordered.idxOf point
  have label_getElem : ∀ {index} (inside : index < ordered.length), label ordered[index] = index :=
    fun inside => ordered_nodup.idxOf_getElem _ inside
  have point_mem : ∀ {point}, point ∈ points → point ∈ ordered := fun member => perm.symm.subset
      member
  have label_lt : ∀ {point}, point ∈ points → label point < ordered.length :=
    fun member => List.idxOf_lt_length_iff.mpr (point_mem member)
  have getElem_label : ∀ {point} (member : point ∈ points), ordered[label point]'(label_lt member)
      = point :=
    fun member => List.getElem_idxOf (label_lt member)
  have separate : ∀ {point other}, point ∈ points.drop split → other ∈ points.take split →
      point ≠ other := by
    intro point other in_drop in_take same
    subst same
    exact List.disjoint_take_drop distinct le_rfl in_take in_drop
  have first_ne_third : ordered[first] ≠ ordered[third] := by
    intro same
    have := (ordered_nodup.getElem_inj_iff).mp same
    subst this
    have sides := interleave.2.2.2.2
    simp only [Separates, min_self, max_self] at sides
    omega
  have second_ne_fourth : ordered[second] ≠ ordered[fourth] := by
    intro same
    have := (ordered_nodup.getElem_inj_iff).mp same
    subst this
    have sides := interleave.2.2.2.2
    tauto
  obtain ⟨inner, inner_mem, inner_adjacent⟩ := exists_path first_mem third_mem first_ne_third
  obtain ⟨inner', inner_mem', inner_adjacent'⟩ := exists_path second_mem fourth_mem second_ne_fourth
  have in_points : ∀ {point} {count : ℕ}, point ∈ points.drop count ∨ point ∈ points.take count →
      point ∈ points := by
    rintro point count (member | member)
    · exact List.mem_of_mem_drop member
    · exact List.mem_of_mem_take member
  have mapped : ∀ (start finish : ℕ) (start_lt : start < ordered.length)
      (finish_lt : finish < ordered.length) (middle : List ℂ),
      (ordered[start] :: (middle ++ [ordered[finish]])).map label =
        start :: (middle.map label ++ [finish]) := by
    intro start finish start_lt finish_lt middle
    simp [label_getElem]
  obtain ⟨start, finish, start', finish', adjacent, adjacent', crossing⟩ :=
    exists_interleave_of_paths second (inner'.map label) fourth first (inner.map label) third
      (by
        rw [← mapped first third first_lt third_lt, ← mapped second fourth second_lt fourth_lt]
        intro point member other member' same
        obtain ⟨point', point_in, rfl⟩ := List.mem_map.mp member
        obtain ⟨other', other_in, rfl⟩ := List.mem_map.mp member'
        have point_drop := inner_mem point' point_in
        have other_take := inner_mem' other' other_in
        have equal : point' = other' := by
          rw [← getElem_label (in_points (Or.inl point_drop)),
            ← getElem_label (in_points (Or.inr other_take))]
          simp only [same]
        exact separate point_drop other_take equal)
      interleave
  rw [← mapped first third first_lt third_lt] at adjacent
  rw [← mapped second fourth second_lt fourth_lt] at adjacent'
  obtain ⟨start_point, finish_point, segment, rfl, rfl⟩ := adjacent.of_map
  obtain ⟨start_point', finish_point', segment', rfl, rfl⟩ := adjacent'.of_map
  have members : ∀ {point}, point ∈ ordered[first] :: (inner ++ [ordered[third]]) → point ∈ points
      :=
    fun member => in_points (Or.inl (inner_mem _ member))
  have members' : ∀ {point}, point ∈ ordered[second] :: (inner' ++ [ordered[fourth]]) →
      point ∈ points := fun member => in_points (Or.inr (inner_mem' _ member))
  obtain ⟨front, back, segment_eq⟩ := segment
  obtain ⟨front', back', segment_eq'⟩ := segment'
  have start_in : start_point ∈ points := members (by rw [segment_eq]; simp)
  have finish_in : finish_point ∈ points := members (by rw [segment_eq]; simp)
  have start_in' : start_point' ∈ points := members' (by rw [segment_eq']; simp)
  have finish_in' : finish_point' ∈ points := members' (by rw [segment_eq']; simp)
  have geometric := convex.properCross_of_interleave crossing (label_lt start_in)
    (label_lt finish_in) (label_lt start_in') (label_lt finish_in')
  rw [getElem_label start_in, getElem_label finish_in, getElem_label start_in',
    getElem_label finish_in'] at geometric
  have later := inner_adjacent start_point finish_point ⟨front, back, segment_eq⟩
  have earlier := inner_adjacent' start_point' finish_point' ⟨front', back', segment_eq'⟩
  have pick : ∀ {list : List ℂ} {first second : ℂ}, Adjacent list first second ∨
      Adjacent list second first → ∃ near far, Adjacent list near far ∧
        ((near = first ∧ far = second) ∨ (near = second ∧ far = first)) := by
    rintro list first second (adjacent | adjacent)
    · exact ⟨first, second, adjacent, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨second, first, adjacent, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨near, far, ⟨before, after, after_eq⟩, after_pair⟩ := pick later
  obtain ⟨near', far', ⟨before', after', before_eq⟩, before_pair⟩ := pick earlier
  refine uncrossed before' near' far' (after' ++ before) near far after ?_
    (geometric.of_adjacent after_pair before_pair)
  rw [← List.take_append_drop split points, before_eq, after_eq]
  simp

end BellmanForest
