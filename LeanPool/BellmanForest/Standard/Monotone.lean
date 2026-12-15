/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Alternation
public import LeanPool.BellmanForest.Standard.Support

/-!
# Support points along a standard polygon

Walk a standard polygon from its first to its last point, and turn
counterclockwise from a direction supported only at the first point. Up to a
direction supported only at the last point, supports are met in walking
order; past it, in reverse walking order. Otherwise four supports would
alternate between the walked and unwalked points.
-/

@[expose] public section


namespace BellmanForest

open Real

/-- A standard polygon, its hull order, and directions supported only at its
first and at its last point. -/
structure Tour (points : List ℂ) where
  /-- The vertices in counterclockwise order around their convex hull. -/
  ordered : List ℂ
  perm : ordered.Perm points
  convex : ConvexCCW ordered
  distinct : points.Nodup
  uncrossed : Uncrossed points
  /-- A direction whose support is attained uniquely at the first vertex. -/
  start : ℂ
  /-- A direction whose support is attained uniquely at the last vertex. -/
  finish : ℂ
  start_ne : start ≠ 0
  finish_ne : finish ≠ 0
  start_strict : ∀ (index : ℕ) (index_lt : index < points.length) (zero_lt : 0 < points.length),
    index ≠ 0 → support start points[index] < support start points[0]
  finish_strict : ∀ (index : ℕ) (index_lt : index < points.length)
    (last_lt : points.length - 1 < points.length),
    index ≠ points.length - 1 →
      support finish points[index] < support finish points[points.length - 1]

theorem getElem_mem_take {points : List ℂ} {index split : ℕ} (index_lt : index < points.length)
    (before : index < split) : points[index] ∈ points.take split := by
  rw [List.mem_iff_getElem]
  exact ⟨index, by simp; omega, by simp⟩

theorem getElem_mem_drop {points : List ℂ} {index split : ℕ} (index_lt : index < points.length)
    (after : split ≤ index) : points[index] ∈ points.drop split := by
  rw [List.mem_iff_getElem]
  refine ⟨index - split, by simp; omega, ?_⟩
  simp only [List.getElem_drop]
  congr 1; omega

/-- A strict support is still strict at the same angle. -/
theorem support_lt_of_same_turn {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    {base : ℝ} (same : ccwTurn base (Complex.arg first) = ccwTurn base (Complex.arg second))
    {lower upper : ℂ} (strict : support first lower < support first upper) :
    support second lower < support second upper := by
  have proportional := support_of_same_turn first_ne second_ne same (upper - lower)
  rw [support_sub, support_sub] at proportional
  have first_pos := norm_pos_iff.mpr first_ne
  have second_pos := norm_pos_iff.mpr second_ne
  nlinarith

theorem ccwTurn_of_le {base first second : ℝ}
    (ordered : ccwTurn base first ≤ ccwTurn base second) :
    ccwTurn first second = ccwTurn base second - ccwTurn base first := by
  rw [ccwTurn_from (first := base)]; simp only [ordered, ↓reduceIte]

theorem ccwTurn_of_lt {base first second : ℝ}
    (ordered : ccwTurn base second < ccwTurn base first) :
    ccwTurn first second = ccwTurn base second - ccwTurn base first + 2 * π := by
  rw [ccwTurn_from (first := base)]; simp only [not_le.mpr ordered, ↓reduceIte]

namespace Tour

variable {points : List ℂ}

/-- Four counterclockwise directions are never supported alternately at
walked and unwalked points. -/
theorem not_four (tour : Tour points) {first second third fourth split : ℕ}
    (first_lt : first < points.length)
    (second_lt : second < points.length) (third_lt : third < points.length)
    (fourth_lt : fourth < points.length)
    (sides : (first < split ∧ third < split ∧ split ≤ second ∧ split ≤ fourth) ∨
      (second < split ∧ fourth < split ∧ split ≤ first ∧ split ≤ third))
    (apart₁₃ : first ≠ third) (apart₂₄ : second ≠ fourth)
    {direction₁ direction₂ direction₃ direction₄ : ℂ} (ne₁ : direction₁ ≠ 0)
    (ne₂ : direction₂ ≠ 0) (ne₃ : direction₃ ≠ 0) (ne₄ : direction₄ ≠ 0) {base : ℝ}
    (lt₁₂ : ccwTurn base (Complex.arg direction₁) < ccwTurn base (Complex.arg direction₂))
    (lt₂₃ : ccwTurn base (Complex.arg direction₂) < ccwTurn base (Complex.arg direction₃))
    (lt₃₄ : ccwTurn base (Complex.arg direction₃) < ccwTurn base (Complex.arg direction₄))
    (supports₁ : ∀ point ∈ points, support direction₁ point ≤ support direction₁ points[first])
    (supports₂ : ∀ point ∈ points, support direction₂ point ≤ support direction₂ points[second])
    (supports₃ : ∀ point ∈ points, support direction₃ point ≤ support direction₃ points[third])
    (supports₄ : ∀ point ∈ points, support direction₄ point ≤ support direction₄ points[fourth]) :
    False := by
  have hull : ∀ (index : ℕ) (index_lt : index < points.length),
      ∃ (corner : ℕ) (corner_lt : corner < tour.ordered.length),
        tour.ordered[corner] = points[index] := fun index index_lt =>
    List.mem_iff_getElem.mp (tour.perm.mem_iff.mpr (List.getElem_mem index_lt))
  obtain ⟨corner₁, corner₁_lt, eq₁⟩ := hull first first_lt
  obtain ⟨corner₂, corner₂_lt, eq₂⟩ := hull second second_lt
  obtain ⟨corner₃, corner₃_lt, eq₃⟩ := hull third third_lt
  obtain ⟨corner₄, corner₄_lt, eq₄⟩ := hull fourth fourth_lt
  have apart : ∀ {index index' : ℕ} {index_lt : index < points.length}
      {index'_lt : index' < points.length} {corner corner' : ℕ}
      {corner_lt : corner < tour.ordered.length} {corner'_lt : corner' < tour.ordered.length},
      tour.ordered[corner] = points[index] → tour.ordered[corner'] = points[index'] →
        index ≠ index' → corner ≠ corner' := by
    intro index index' index_lt index'_lt corner corner' corner_lt corner'_lt eq eq' ne same
    subst same
    exact ne ((tour.distinct.getElem_inj_iff).mp (eq.symm.trans eq'))
  have lift : ∀ {direction : ℂ} {index : ℕ} {index_lt : index < points.length} {corner : ℕ}
      {corner_lt : corner < tour.ordered.length}, tour.ordered[corner] = points[index] →
      (∀ point ∈ points, support direction point ≤ support direction points[index]) →
      ∀ point ∈ tour.ordered, support direction point ≤ support direction tour.ordered[corner] := by
    intro direction index index_lt corner corner_lt eq supports point member
    rw [eq]; exact supports point (tour.perm.mem_iff.mp member)
  have distinct : first ≠ second ∧ first ≠ third ∧ first ≠ fourth ∧ second ≠ third ∧
      second ≠ fourth ∧ third ≠ fourth := by omega
  obtain ⟨d₁₂, d₁₃, d₁₄, d₂₃, d₂₄, d₃₄⟩ := distinct
  have cyclic₁₂₃ := tour.convex.cyclic_of_supports corner₁_lt corner₂_lt corner₃_lt
    (apart eq₁ eq₂ d₁₂) (apart eq₂ eq₃ d₂₃) (apart eq₁ eq₃ d₁₃) ne₁ ne₂ ne₃ lt₁₂ lt₂₃
    (lift eq₁ supports₁) (lift eq₂ supports₂) (lift eq₃ supports₃)
  have cyclic₁₃₄ := tour.convex.cyclic_of_supports corner₁_lt corner₃_lt corner₄_lt
    (apart eq₁ eq₃ d₁₃) (apart eq₃ eq₄ d₃₄) (apart eq₁ eq₄ d₁₄) ne₁ ne₃ ne₄ (lt₁₂.trans lt₂₃) lt₃₄
    (lift eq₁ supports₁) (lift eq₃ supports₃) (lift eq₄ supports₄)
  have c₂₄ := apart eq₂ eq₄ d₂₄
  have c₁₃ := apart eq₁ eq₃ d₁₃
  simp only [Cyclic] at cyclic₁₂₃ cyclic₁₃₄
  rcases sides with ⟨side₁, side₃, side₂, side₄⟩ | ⟨side₂, side₄, side₁, side₃⟩
  · exact tour.uncrossed.not_alternating tour.distinct tour.perm tour.convex split
      (first := corner₂) (second := corner₁) (third := corner₄) (fourth := corner₃)
      (by simp only [Interleave, Separates]; omega) corner₂_lt corner₁_lt corner₄_lt corner₃_lt
      (eq₂ ▸ getElem_mem_drop second_lt side₂) (eq₄ ▸ getElem_mem_drop fourth_lt side₄)
      (eq₁ ▸ getElem_mem_take first_lt side₁) (eq₃ ▸ getElem_mem_take third_lt side₃)
  · exact tour.uncrossed.not_alternating tour.distinct tour.perm tour.convex split
      (first := corner₁) (second := corner₂) (third := corner₃) (fourth := corner₄)
      (by simp only [Interleave, Separates]; omega) corner₁_lt corner₂_lt corner₃_lt corner₄_lt
      (eq₁ ▸ getElem_mem_drop first_lt side₁) (eq₃ ▸ getElem_mem_drop third_lt side₃)
      (eq₂ ▸ getElem_mem_take second_lt side₂) (eq₄ ▸ getElem_mem_take fourth_lt side₄)

theorem start_supports (tour : Tour points) (zero_lt : 0 < points.length) :
    ∀ point ∈ points, support tour.start point ≤ support tour.start points[0] := by
  intro point member
  obtain ⟨index, index_lt, rfl⟩ := List.mem_iff_getElem.mp member
  rcases eq_or_ne index 0 with rfl | ne
  · exact le_rfl
  · exact (tour.start_strict index index_lt zero_lt ne).le

theorem finish_supports (tour : Tour points) (last_lt : points.length - 1 < points.length) :
    ∀ point ∈ points,
      support tour.finish point ≤ support tour.finish points[points.length - 1] := by
  intro point member
  obtain ⟨index, index_lt, rfl⟩ := List.mem_iff_getElem.mp member
  rcases eq_or_ne index (points.length - 1) with rfl | ne
  · exact le_rfl
  · exact (tour.finish_strict index index_lt last_lt ne).le

/-- Turning counterclockwise from the start direction up to the finish
direction, supports are met in walking order. -/
theorem index_le_of_rising (tour : Tour points) {early late : ℂ} (early_ne : early ≠ 0)
    (late_ne : late ≠ 0) {first second : ℕ} (first_lt : first < points.length)
    (second_lt : second < points.length)
    (supports_early : ∀ point ∈ points, support early point ≤ support early points[first])
    (supports_late : ∀ point ∈ points, support late point ≤ support late points[second])
    (rising : ccwTurn (Complex.arg tour.start) (Complex.arg early) <
      ccwTurn (Complex.arg tour.start) (Complex.arg late))
    (bound : ccwTurn (Complex.arg tour.start) (Complex.arg late) ≤
      ccwTurn (Complex.arg tour.start) (Complex.arg tour.finish)) :
    first ≤ second := by
  by_contra not_le'
  have after := not_le.mp not_le'
  set S := Complex.arg tour.start with S_def
  have zero_lt : 0 < points.length := by omega
  have last_lt : points.length - 1 < points.length := by omega
  have start_gap : ∀ (index : ℕ) (index_lt : index < points.length), index ≠ 0 →
      (0 : ℝ) < support tour.start (points[0] - points[index]) := fun index index_lt ne => by
    rw [support_sub]; linarith [tour.start_strict index index_lt zero_lt ne]
  have finish_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      index ≠ points.length - 1 →
        0 < support tour.finish (points[points.length - 1] - points[index]) :=
    fun index index_lt ne => by
      rw [support_sub]; linarith [tour.finish_strict index index_lt last_lt ne]
  have early_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      0 ≤ support early (points[first] - points[index]) := fun index index_lt => by
    rw [support_sub]; linarith [supports_early _ (List.getElem_mem index_lt)]
  have late_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      0 ≤ support late (points[second] - points[index]) := fun index index_lt => by
    rw [support_sub]; linarith [supports_late _ (List.getElem_mem index_lt)]
  have start_self : ccwTurn S S = 0 := ccwTurn_self S
  have finish_self := ccwTurn_self (Complex.arg tour.finish)
  have early_nonneg := ccwTurn_nonneg S (Complex.arg early)
  have finish_lt := ccwTurn_lt S (Complex.arg tour.finish)
  have early_pos : 0 < ccwTurn S (Complex.arg early) := by
    rcases early_nonneg.lt_or_eq with positive | zero
    · exact positive
    · exfalso
      have := support_lt_of_same_turn tour.start_ne early_ne (base := S) (start_self.trans zero)
        (tour.start_strict first first_lt zero_lt (by omega))
      linarith [supports_early points[0] (List.getElem_mem zero_lt)]
  have late_lt : ccwTurn S (Complex.arg late) < ccwTurn S (Complex.arg tour.finish) := by
    rcases bound.lt_or_eq with less | same
    · exact less
    · exfalso
      have := support_lt_of_same_turn tour.finish_ne late_ne (base := S) same.symm
        (tour.finish_strict second second_lt last_lt (by omega))
      linarith [supports_late _ (List.getElem_mem last_lt)]
  rcases eq_or_ne first (points.length - 1) with first_last | first_inner
  · subst first_last
    by_cases span : ccwTurn S (Complex.arg tour.finish) - ccwTurn S (Complex.arg early) ≤ π
    · have := support_pos_between early_ne late_ne tour.finish_ne (base := S) rising late_lt span
        (point := points[points.length - 1] - points[second])
        (early_gap second second_lt) (finish_gap second second_lt (by omega)).le
        (Or.inr (finish_gap second second_lt (by omega)))
      rw [support_sub] at this
      linarith [supports_late _ (List.getElem_mem last_lt)]
    · have to_start := ccwTurn_of_lt (base := S) (first := Complex.arg tour.finish) (second := S)
        (by rw [start_self]; linarith)
      have to_early := ccwTurn_of_lt (base := S) (first := Complex.arg tour.finish)
        (second := Complex.arg early) (by linarith)
      have gap := finish_gap 0 zero_lt (by omega)
      have := support_pos_between tour.finish_ne tour.start_ne early_ne
        (base := Complex.arg tour.finish) (by rw [finish_self, to_start, start_self]; linarith)
        (by rw [to_start, to_early, start_self]; linarith)
        (by rw [to_early, finish_self]; linarith)
        (point := points[points.length - 1] - points[0])
        gap.le (early_gap 0 zero_lt) (Or.inl gap)
      rw [support_sub] at this
      linarith [tour.start_strict (points.length - 1) last_lt zero_lt (by omega)]
  rcases eq_or_ne second 0 with second_zero | second_inner
  · subst second_zero
    by_cases span : ccwTurn S (Complex.arg late) ≤ π
    · have := support_pos_between tour.start_ne early_ne late_ne (base := S)
        (by rw [start_self]; exact early_pos) rising (by rw [start_self]; linarith)
        (point := points[0] - points[first])
        (start_gap first first_lt (by omega)).le (late_gap first first_lt)
        (Or.inl (start_gap first first_lt (by omega)))
      rw [support_sub] at this
      linarith [supports_early _ (List.getElem_mem zero_lt)]
    · have to_finish := ccwTurn_of_le (base := S) (first := Complex.arg late)
        (second := Complex.arg tour.finish) bound
      have to_start := ccwTurn_of_lt (base := S) (first := Complex.arg late) (second := S)
        (by rw [start_self]; linarith)
      have late_self := ccwTurn_self (Complex.arg late)
      have gap := start_gap (points.length - 1) last_lt (by omega)
      have := support_pos_between late_ne tour.finish_ne tour.start_ne
        (base := Complex.arg late) (by rw [late_self, to_finish]; linarith)
        (by rw [to_finish, to_start, start_self]; linarith)
        (by rw [to_start, late_self, start_self]; linarith)
        (point := points[0] - points[points.length - 1])
        (late_gap _ last_lt) gap.le (Or.inr gap)
      rw [support_sub] at this
      linarith [tour.finish_strict 0 zero_lt last_lt (by omega)]
  exact tour.not_four zero_lt first_lt second_lt last_lt (split := second + 1)
    (Or.inl ⟨by omega, by omega, by omega, by omega⟩) (Ne.symm second_inner) first_inner
    tour.start_ne early_ne late_ne tour.finish_ne (base := S) (by rw [start_self]; exact early_pos)
    rising late_lt (tour.start_supports zero_lt) supports_early supports_late
    (tour.finish_supports last_lt)

/-- Turning counterclockwise from the finish direction back to the start
direction, supports are met in reverse walking order. -/
theorem index_le_of_falling (tour : Tour points) {early late : ℂ} (early_ne : early ≠ 0)
    (late_ne : late ≠ 0) {first second : ℕ} (first_lt : first < points.length)
    (second_lt : second < points.length)
    (supports_early : ∀ point ∈ points, support early point ≤ support early points[first])
    (supports_late : ∀ point ∈ points, support late point ≤ support late points[second])
    (bound : ccwTurn (Complex.arg tour.start) (Complex.arg tour.finish) ≤
      ccwTurn (Complex.arg tour.start) (Complex.arg early))
    (rising : ccwTurn (Complex.arg tour.start) (Complex.arg early) <
      ccwTurn (Complex.arg tour.start) (Complex.arg late)) :
    second ≤ first := by
  by_contra not_le'
  have before := not_le.mp not_le'
  set S := Complex.arg tour.start with S_def
  have zero_lt : 0 < points.length := by omega
  have last_lt : points.length - 1 < points.length := by omega
  have start_gap : ∀ (index : ℕ) (index_lt : index < points.length), index ≠ 0 →
      (0 : ℝ) < support tour.start (points[0] - points[index]) := fun index index_lt ne => by
    rw [support_sub]; linarith [tour.start_strict index index_lt zero_lt ne]
  have finish_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      index ≠ points.length - 1 →
        0 < support tour.finish (points[points.length - 1] - points[index]) :=
    fun index index_lt ne => by
      rw [support_sub]; linarith [tour.finish_strict index index_lt last_lt ne]
  have early_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      0 ≤ support early (points[first] - points[index]) := fun index index_lt => by
    rw [support_sub]; linarith [supports_early _ (List.getElem_mem index_lt)]
  have late_gap : ∀ (index : ℕ) (index_lt : index < points.length),
      0 ≤ support late (points[second] - points[index]) := fun index index_lt => by
    rw [support_sub]; linarith [supports_late _ (List.getElem_mem index_lt)]
  have start_self : ccwTurn S S = 0 := ccwTurn_self S
  have finish_self := ccwTurn_self (Complex.arg tour.finish)
  have early_self := ccwTurn_self (Complex.arg early)
  have late_self := ccwTurn_self (Complex.arg late)
  have finish_nonneg := ccwTurn_nonneg S (Complex.arg tour.finish)
  have late_lt := ccwTurn_lt S (Complex.arg late)
  have early_after : ccwTurn S (Complex.arg tour.finish) < ccwTurn S (Complex.arg early) := by
    rcases bound.lt_or_eq with less | same
    · exact less
    · exfalso
      have := support_lt_of_same_turn tour.finish_ne early_ne (base := S) same
        (tour.finish_strict first first_lt last_lt (by omega))
      linarith [supports_early _ (List.getElem_mem last_lt)]
  have finish_pos : 0 < ccwTurn S (Complex.arg tour.finish) := by
    rcases finish_nonneg.lt_or_eq with positive | zero
    · exact positive
    · exfalso
      have := support_lt_of_same_turn tour.start_ne tour.finish_ne (base := S)
        (start_self.trans zero) (tour.start_strict (points.length - 1) last_lt zero_lt (by omega))
      linarith [tour.finish_strict 0 zero_lt last_lt (by omega)]
  rcases eq_or_ne first 0 with first_zero | first_inner
  · subst first_zero
    by_cases span : 2 * π - ccwTurn S (Complex.arg early) ≤ π
    · have to_late := ccwTurn_of_le (base := S) (first := Complex.arg early)
        (second := Complex.arg late) rising.le
      have to_start := ccwTurn_of_lt (base := S) (first := Complex.arg early) (second := S)
        (by rw [start_self]; linarith)
      have := support_pos_between early_ne late_ne tour.start_ne (base := Complex.arg early)
        (by rw [early_self, to_late]; linarith) (by rw [to_late, to_start, start_self]; linarith)
        (by rw [to_start, early_self, start_self]; linarith)
        (point := points[0] - points[second])
        (early_gap second second_lt) (start_gap second second_lt (by omega)).le
        (Or.inr (start_gap second second_lt (by omega)))
      rw [support_sub] at this
      linarith [supports_late _ (List.getElem_mem zero_lt)]
    · have gap := start_gap (points.length - 1) last_lt (by omega)
      have := support_pos_between tour.start_ne tour.finish_ne early_ne (base := S)
        (by rw [start_self]; exact finish_pos) early_after (by rw [start_self]; linarith)
        (point := points[0] - points[points.length - 1])
        gap.le (early_gap _ last_lt) (Or.inl gap)
      rw [support_sub] at this
      linarith [tour.finish_strict 0 zero_lt last_lt (by omega)]
  rcases eq_or_ne second (points.length - 1) with second_last | second_inner
  · subst second_last
    by_cases span : ccwTurn S (Complex.arg late) - ccwTurn S (Complex.arg tour.finish) ≤ π
    · have := support_pos_between tour.finish_ne early_ne late_ne (base := S) early_after rising
        span (point := points[points.length - 1] - points[first])
        (finish_gap first first_lt (by omega)).le (late_gap first first_lt)
        (Or.inl (finish_gap first first_lt (by omega)))
      rw [support_sub] at this
      linarith [supports_early _ (List.getElem_mem last_lt)]
    · have to_start := ccwTurn_of_lt (base := S) (first := Complex.arg late) (second := S)
        (by rw [start_self]; linarith)
      have to_finish := ccwTurn_of_lt (base := S) (first := Complex.arg late)
        (second := Complex.arg tour.finish) (by linarith)
      have gap := finish_gap 0 zero_lt (by omega)
      have := support_pos_between late_ne tour.start_ne tour.finish_ne (base := Complex.arg late)
        (by rw [late_self, to_start, start_self]; linarith)
        (by rw [to_start, to_finish, start_self]; linarith)
        (by rw [to_finish, late_self]; linarith)
        (point := points[points.length - 1] - points[0])
        (late_gap 0 zero_lt) gap.le (Or.inr gap)
      rw [support_sub] at this
      linarith [tour.start_strict (points.length - 1) last_lt zero_lt (by omega)]
  have to_early := ccwTurn_of_le (base := S) (first := Complex.arg tour.finish)
    (second := Complex.arg early) bound
  have to_late := ccwTurn_of_le (base := S) (first := Complex.arg tour.finish)
    (second := Complex.arg late) (bound.trans rising.le)
  have to_start := ccwTurn_of_lt (base := S) (first := Complex.arg tour.finish) (second := S)
    (by rw [start_self]; exact finish_pos)
  exact tour.not_four last_lt first_lt second_lt zero_lt (split := first + 1)
    (Or.inr ⟨by omega, by omega, by omega, by omega⟩) second_inner.symm first_inner
    tour.finish_ne early_ne late_ne tour.start_ne (base := Complex.arg tour.finish)
    (by rw [finish_self, to_early]; linarith) (by rw [to_early, to_late]; linarith)
    (by rw [to_late, to_start, start_self]; linarith) (tour.finish_supports last_lt)
    supports_early supports_late (tour.start_supports zero_lt)

end Tour

end BellmanForest
