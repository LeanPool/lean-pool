/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Analysis.LocallyConvex.Separation

public import LeanPool.BellmanForest.Standard.Greedy
public import LeanPool.BellmanForest.Standard.Monotone
public import LeanPool.BellmanForest.Standard.Reduction

/-!
# Scheduling contacts along a standard polygon

Meet each contact at a point of the standard polygon supporting its
direction, and at each point in order of the angular distance to the finish
direction, farthest first, on the side not containing the start direction.
The key `(point, rank)` then rises from the start direction to the finish
direction and falls back: it has no valley, so no four contacts alternate
across a split and every order of the keys, either way, is a deque order.
-/

@[expose] public section


namespace BellmanForest

open Real

theorem support_eq_apply (functional : ℂ →L[ℝ] ℝ) (point : ℂ) :
    functional point = point.re * functional 1 + point.im * functional Complex.I := by
  conv_lhs => rw [show point = point.re • (1 : ℂ) + point.im • Complex.I by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;> ring]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A point of an extreme list is the only support of some direction. -/
theorem Extreme.exists_strict {points : List ℂ} (extreme : Extreme points) {point : ℂ}
    (member : point ∈ points) :
    ∃ direction : ℂ, direction ≠ 0 ∧
      ∀ other ∈ points, other ≠ point → support direction other < support direction point := by
  let others : Set ℂ := {other | other ∈ points ∧ other ≠ point}
  by_cases empty : others = ∅
  · refine ⟨1, one_ne_zero, fun other other_mem other_ne => ?_⟩
    have : other ∈ others := ⟨other_mem, other_ne⟩
    rw [empty] at this
    exact absurd this (Set.notMem_empty other)
  obtain ⟨witness, witness_mem⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have finite : others.Finite := (List.finite_toSet points).subset fun other within => within.1
  obtain ⟨functional, threshold, below, above⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ others) (finite.isCompact_convexHull (𝕜 := ℝ)).isClosed
    (extreme.not_mem_convexHull member subset_rfl)
  have evaluate : ∀ target, support ⟨-functional 1, -functional Complex.I⟩ target =
      -functional target := fun target => by
    rw [support_eq_apply functional target]; simp only [support]; ring
  refine ⟨⟨-functional 1, -functional Complex.I⟩, fun zero => ?_,
    fun other other_mem other_ne => ?_⟩
  · have one_zero : functional 1 = 0 := by
      have := congrArg Complex.re zero; simp at this; linarith
    have i_zero : functional Complex.I = 0 := by
      have := congrArg Complex.im zero; simp at this; linarith
    have vanish : ∀ target, functional target = 0 := fun target => by
      rw [support_eq_apply, one_zero, i_zero]; ring
    have := above witness (subset_convexHull ℝ others witness_mem)
    rw [vanish] at this below
    linarith
  · rw [evaluate, evaluate]
    linarith [above other (subset_convexHull ℝ others ⟨other_mem, other_ne⟩)]

/-- Every nonempty standard polygon has a tour. -/
theorem Extreme.tour {points : List ℂ} (extreme : Extreme points) (uncrossed : Uncrossed points)
    (nonempty : 0 < points.length) : Nonempty (Tour points) := by
  obtain ⟨ordered, perm, convex⟩ := extreme.exists_convexCCW
  have distinct := extreme.nodup
  have last_lt : points.length - 1 < points.length := by omega
  obtain ⟨start, start_ne, start_strict⟩ := extreme.exists_strict (List.getElem_mem nonempty)
  obtain ⟨finish, finish_ne, finish_strict⟩ := extreme.exists_strict (List.getElem_mem last_lt)
  exact ⟨Tour.mk ordered perm convex distinct uncrossed start finish start_ne finish_ne
    (fun index index_lt _ ne => start_strict _ (List.getElem_mem index_lt)
      fun same => ne ((distinct.getElem_inj_iff).mp same))
    (fun index index_lt _ ne => finish_strict _ (List.getElem_mem index_lt)
      fun same => ne ((distinct.getElem_inj_iff).mp same))⟩

/-- A key that rises up to `peak` and falls after it has no valley. -/
theorem no_valley {ι κ : Type*} [LinearOrder κ] {position : ι → ℝ} {key : ι → κ} {peak : ℝ}
    (rise : ∀ early late, position early < position late → position late ≤ peak →
      key early < key late)
    (fall : ∀ early late, peak ≤ position early → position early < position late →
      key late < key early)
    {left middle right : ι} (left_middle : position left < position middle)
    (middle_right : position middle < position right) (below_left : key middle ≤ key left)
    (below_right : key middle ≤ key right) : False := by
  rcases le_or_gt (position middle) peak with before | after
  · exact (rise left middle left_middle before).not_ge below_left
  · exact (fall middle right after.le middle_right).not_ge below_right

/-- Without valleys, four alternating directions are never split two and two
by the key, either way. -/
theorem not_alternates_of_no_valley {ι κ : Type*} [LinearOrder κ] {position : ι → ℝ}
    {key : ι → κ} {peak : ℝ} (base : ℝ) {angleOf : ι → ℝ}
    (position_eq : ∀ item, position item = ccwTurn base (angleOf item))
    (rise : ∀ early late, position early < position late → position late ≤ peak →
      key early < key late)
    (fall : ∀ early late, peak ≤ position early → position early < position late →
      key late < key early)
    {first second third fourth : ι}
    (alternates : Alternates (angleOf first) (angleOf second) (angleOf third) (angleOf fourth))
    (split : (key first ≤ key second ∧ key first ≤ key fourth ∧ key third ≤ key second ∧
        key third ≤ key fourth) ∨
      (key second ≤ key first ∧ key second ≤ key third ∧ key fourth ≤ key first ∧
        key fourth ≤ key third)) : False := by
  obtain ⟨positive, second_third, third_fourth⟩ := alternates
  rw [ccwTurn_from (first := base) (second := angleOf first) (target := angleOf second)]
    at positive second_third
  rw [ccwTurn_from (first := base) (second := angleOf first) (target := angleOf third)]
    at second_third third_fourth
  rw [ccwTurn_from (first := base) (second := angleOf first) (target := angleOf fourth)]
    at third_fourth
  have := ccwTurn_lt base (angleOf second)
  have := ccwTurn_lt base (angleOf third)
  have := ccwTurn_lt base (angleOf fourth)
  have := ccwTurn_nonneg base (angleOf first)
  have := ccwTurn_nonneg base (angleOf second)
  have := ccwTurn_nonneg base (angleOf third)
  have := ccwTurn_nonneg base (angleOf fourth)
  have := ccwTurn_lt base (angleOf first)
  simp only [← position_eq] at *
  rcases split with ⟨first_second, first_fourth, third_second, third_fourth'⟩ |
    ⟨second_first, second_third', fourth_first, fourth_third⟩ <;>
  split_ifs at positive second_third third_fourth <;>
  first
    | exact no_valley rise fall (left := second) (middle := third) (right := fourth)
        (by linarith) (by linarith) third_second third_fourth'
    | exact no_valley rise fall (left := fourth) (middle := first) (right := second)
        (by linarith) (by linarith) first_fourth first_second
    | exact no_valley rise fall (left := first) (middle := second) (right := third)
        (by linarith) (by linarith) second_first second_third'
    | exact no_valley rise fall (left := third) (middle := fourth) (right := first)
        (by linarith) (by linarith) fourth_third fourth_first

namespace RotationTree

variable {tree : RotationTree}

/-- Contacts of a covering standard polygon can be met at supports of their
directions, in an order of keys such that every key order is a deque order. -/
theorem exists_schedule (nonzero : ∀ item : ℕ × ℕ, item.1 < tree.headings.length → item.2 < 3 →
      tree.contactOf item ≠ 0)
    {points : List ℂ} (covers : tree.Covers points) (extreme : Extreme points)
    (uncrossed : Uncrossed points) :
    ∃ (vertex : ℕ × ℕ → ℕ) (rank : ℕ × ℕ → ℝ),
      (∀ item : ℕ × ℕ, item.1 < tree.headings.length → item.2 < 3 →
        ∃ vertex_lt : vertex item < points.length, ∀ point ∈ points,
          pairing (tree.contactOf item) point ≤ pairing (tree.contactOf item) points[vertex item]) ∧
      (∀ item, -(2 * π) < rank item ∧ rank item ≤ 0) ∧
      ∀ visits : List (ℕ × ℕ), (∀ item ∈ visits, item.1 < tree.headings.length ∧ item.2 < 3) →
        (visits.Pairwise (fun early late =>
            toLex (vertex early, rank early) ≤ toLex (vertex late, rank late)) ∨
          visits.Pairwise (fun early late =>
            toLex (vertex late, rank late) ≤ toLex (vertex early, rank early))) →
        tree.dequeOrdered visits = true := by
  rcases Nat.eq_zero_or_pos points.length with empty | nonempty
  · have none : ∀ item : ℕ × ℕ, item.1 < tree.headings.length → False := by
      intro item valid
      obtain ⟨chosen, chosen_mem, -⟩ := covers item.1 valid
      have := chosen_mem 0 (by norm_num)
      rw [List.length_eq_zero_iff.mp empty] at this
      simp at this
    refine ⟨fun _ => 0, fun _ => 0, fun item valid => absurd (none item valid) id,
      fun _ => ⟨by linarith [two_pi_pos], le_rfl⟩, fun visits valid _ => ?_⟩
    cases visits with
    | nil => rfl
    | cons item _ => exact absurd (none item (valid item (by simp)).1) id
  obtain ⟨tour⟩ := extreme.tour uncrossed nonempty
  have best : ∀ item : ℕ × ℕ, ∃ index, ∃ index_lt : index < points.length, ∀ point ∈ points,
      pairing (tree.contactOf item) point ≤ pairing (tree.contactOf item) points[index] := by
    intro item
    have : points.toFinset.Nonempty := ⟨points[0], List.mem_toFinset.mpr (List.getElem_mem _)⟩
    obtain ⟨best, best_mem, largest⟩ :=
      points.toFinset.exists_max_image (pairing (tree.contactOf item)) this
    obtain ⟨index, index_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp best_mem)
    exact ⟨index, index_lt, fun point member => largest point (List.mem_toFinset.mpr member)⟩
  choose vertex vertex_lt vertex_max using best
  let position := fun item : ℕ × ℕ =>
    ccwTurn (Complex.arg tour.start) (angle (tree.contactOf item))
  let peak := ccwTurn (Complex.arg tour.start) (Complex.arg tour.finish)
  let rank := fun item : ℕ × ℕ => -|position item - peak|
  have peak_lt := ccwTurn_lt (Complex.arg tour.start) (Complex.arg tour.finish)
  have peak_nonneg := ccwTurn_nonneg (Complex.arg tour.start) (Complex.arg tour.finish)
  have rise : ∀ early late : ℕ × ℕ, early.1 < tree.headings.length ∧ early.2 < 3 →
      late.1 < tree.headings.length ∧ late.2 < 3 → position early < position late →
      position late ≤ peak → toLex (vertex early, rank early) < toLex (vertex late, rank late) := by
    intro early late early_valid late_valid ordered bounded
    have := tour.index_le_of_rising (direction_ne (nonzero early early_valid.1 early_valid.2))
      (direction_ne (nonzero late late_valid.1 late_valid.2)) (vertex_lt early) (vertex_lt late)
      (vertex_max early) (vertex_max late) ordered bounded
    have ranked : rank early < rank late := by
      simp only [rank, abs_of_nonpos (by linarith : position early - peak ≤ 0),
        abs_of_nonpos (by linarith : position late - peak ≤ 0)]
      linarith
    rw [Prod.Lex.toLex_lt_toLex]
    rcases this.lt_or_eq with less | same
    · exact Or.inl less
    · exact Or.inr ⟨same, ranked⟩
  have fall : ∀ early late : ℕ × ℕ, early.1 < tree.headings.length ∧ early.2 < 3 →
      late.1 < tree.headings.length ∧ late.2 < 3 → peak ≤ position early →
      position early < position late →
      toLex (vertex late, rank late) < toLex (vertex early, rank early) := by
    intro early late early_valid late_valid bounded ordered
    have := tour.index_le_of_falling (direction_ne (nonzero early early_valid.1 early_valid.2))
      (direction_ne (nonzero late late_valid.1 late_valid.2)) (vertex_lt early) (vertex_lt late)
      (vertex_max early) (vertex_max late) bounded ordered
    have ranked : rank late < rank early := by
      simp only [rank, abs_of_nonneg (by linarith : 0 ≤ position early - peak),
        abs_of_nonneg (by linarith : 0 ≤ position late - peak)]
      linarith
    rw [Prod.Lex.toLex_lt_toLex]
    rcases this.lt_or_eq with less | same
    · exact Or.inl less
    · exact Or.inr ⟨same, ranked⟩
  refine ⟨vertex, rank, fun item _ _ => ⟨vertex_lt item, vertex_max item⟩, fun item => ?_,
    fun visits valid monotone => ?_⟩
  · have := ccwTurn_lt (Complex.arg tour.start) (angle (tree.contactOf item))
    have := ccwTurn_nonneg (Complex.arg tour.start) (angle (tree.contactOf item))
    have : |position item - peak| < 2 * π := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have := abs_nonneg (position item - peak)
    exact ⟨by simp only [rank]; linarith, by simp only [rank]; linarith⟩
  refine dequeOrdered_of_noAlternation (fun item member =>
    nonzero item (valid item member).1 (valid item member).2) ?_
  intro front back split first first_mem third third_mem second second_mem fourth fourth_mem
    alternates
  obtain ⟨visits_front, visits_back, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp split
  obtain ⟨first_item, first_item_mem, rfl⟩ := List.mem_map.mp first_mem
  obtain ⟨third_item, third_item_mem, rfl⟩ := List.mem_map.mp third_mem
  obtain ⟨second_item, second_item_mem, rfl⟩ := List.mem_map.mp second_mem
  obtain ⟨fourth_item, fourth_item_mem, rfl⟩ := List.mem_map.mp fourth_mem
  let items : Type := {item : ℕ × ℕ // item.1 < tree.headings.length ∧ item.2 < 3}
  have valid_of : ∀ item ∈ visits_front ++ visits_back,
      item.1 < tree.headings.length ∧ item.2 < 3 := valid
  let lift := fun (item : ℕ × ℕ) (member : item ∈ visits_front ++ visits_back) =>
    (⟨item, valid_of item member⟩ : items)
  have front_mem : ∀ {item}, item ∈ visits_front → item ∈ visits_front ++ visits_back :=
    fun member => List.mem_append_left _ member
  have back_mem : ∀ {item}, item ∈ visits_back → item ∈ visits_front ++ visits_back :=
    fun member => List.mem_append_right _ member
  refine not_alternates_of_no_valley (Complex.arg tour.start)
    (position := fun item : items => position item.val)
    (key := fun item : items => toLex (vertex item.val, rank item.val))
    (angleOf := fun item : items => angle (tree.contactOf item.val)) (fun _ => rfl)
    (fun early late => rise early.val late.val early.property late.property)
    (fun early late => fall early.val late.val early.property late.property)
    (first := lift first_item (front_mem first_item_mem))
    (second := lift second_item (back_mem second_item_mem))
    (third := lift third_item (front_mem third_item_mem))
    (fourth := lift fourth_item (back_mem fourth_item_mem)) alternates ?_
  rcases monotone with ascending | descending
  · have across := (List.pairwise_append.mp ascending).2.2
    exact Or.inl ⟨across _ first_item_mem _ second_item_mem, across _ first_item_mem _
      fourth_item_mem, across _ third_item_mem _ second_item_mem,
      across _ third_item_mem _ fourth_item_mem⟩
  · have across := (List.pairwise_append.mp descending).2.2
    exact Or.inr ⟨across _ first_item_mem _ second_item_mem, across _ third_item_mem _
      second_item_mem, across _ first_item_mem _ fourth_item_mem,
      across _ third_item_mem _ fourth_item_mem⟩

end RotationTree

end BellmanForest
