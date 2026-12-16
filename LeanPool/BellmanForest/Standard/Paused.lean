/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Polyline

/-!
# Polygons walked with a pause at each point

The clock of the pausing walk is itself a polygon: its real part is the arc
length walked so far, and it climbs up and back down a vertical leg of length
`pause` at each point. Reading the polygon through the points at that real
part pauses at each point and stays 1-Lipschitz.
-/

@[expose] public section


namespace BellmanForest

open Complex

/-- The clock: horizontal legs walk the polygon, vertical legs pause. -/
noncomputable def timeline (pause : ℝ) : ℝ → List ℂ → List ℂ
  | _, [] => []
  | start, [_] => [start, start + pause * I, start]
  | start, first :: second :: rest =>
      start :: (start + pause * I) :: start ::
        timeline pause (start + dist first second) (second :: rest)

theorem timeline_cons (pause start : ℝ) (first : ℂ) (rest : List ℂ) :
    ∃ tail, timeline pause start (first :: rest) =
      (start : ℂ) :: (start + pause * I) :: (start : ℂ) :: tail := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons second rest => exact ⟨_, rfl⟩

theorem dist_up (start : ℝ) {pause : ℝ} (nonneg : 0 ≤ pause) :
    dist (start : ℂ) (start + pause * I) = pause := by
  simp [abs_of_nonneg nonneg]

theorem dist_along (start : ℝ) {along : ℝ} (nonneg : 0 ≤ along) :
    dist (start : ℂ) ((start + along : ℝ) : ℂ) = along := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show start - (start + along) = -along by ring, abs_neg, abs_of_nonneg nonneg]

theorem chordLength_timeline {pause : ℝ} (nonneg : 0 ≤ pause) :
    ∀ (start : ℝ) (points : List ℂ),
      chordLength (timeline pause start points) = chordLength points + 2 * points.length * pause
  | _, [] => by simp [timeline, chordLength]
  | start, [_] => by
    simp only [timeline, chordLength, dist_comm _ (start : ℂ), dist_up start nonneg]
    simp
    ring
  | start, first :: second :: rest => by
    have later := chordLength_timeline nonneg (start + dist first second) (second :: rest)
    obtain ⟨tail, unfolded⟩ := timeline_cons pause (start + dist first second) second rest
    rw [unfolded] at later
    simp only [timeline, unfolded, chordLength, dist_comm _ (start : ℂ), dist_up start nonneg,
      dist_along start dist_nonneg] at later ⊢
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at later ⊢
    linarith

theorem polyline_skip {first second : ℂ} {rest : List ℂ} {time : ℝ}
    (beyond : dist first second ≤ time) :
    polyline (first :: second :: rest) time = polyline (second :: rest) (time - dist first second)
        := by
  simp only [polyline]
  rw [segmentPoint_finish _ _ beyond, max_eq_left beyond, add_sub_cancel]

theorem arrival_succ (first second : ℂ) (rest : List ℂ) (index : ℕ) :
    arrival (first :: second :: rest) (index + 1) = dist first second + arrival (second :: rest)
        index := by
  simp [arrival, List.take_succ_cons, chordLength]

/-- During the pause at a point, the clock reads the arc length up to it. -/
theorem timeline_pause {pause : ℝ} (nonneg : 0 ≤ pause) :
    ∀ (start : ℝ) (points : List ℂ) (index : ℕ), index < points.length →
      ∀ along ∈ Set.Icc 0 pause,
        (polyline (timeline pause start points)
          (arrival points index + 2 * index * pause + along)).re = start + arrival points index
  | start, first :: rest, 0, _, along, ⟨along_nonneg, along_le⟩ => by
    obtain ⟨tail, unfolded⟩ := timeline_cons pause start first rest
    have first_arrival : arrival (first :: rest) 0 = 0 := by simp [arrival, chordLength]
    rw [unfolded, first_arrival]
    simp only [polyline, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add, dist_up start nonneg,
      max_eq_right along_le, sub_self]
    simp [segmentPoint, polyline_zero]
  | start, first :: second :: rest, index + 1, inside, along, within => by
    have later := timeline_pause nonneg (start + dist first second) (second :: rest) index
      (by simpa using inside) along within
    obtain ⟨tail, unfolded⟩ := timeline_cons pause (start + dist first second) second rest
    rw [unfolded] at later
    have arrival_nonneg := (arrival_mem (second :: rest) index).1
    have index_nonneg : (0 : ℝ) ≤ index := Nat.cast_nonneg index
    have step_nonneg : 0 ≤ (index : ℝ) * pause := mul_nonneg index_nonneg nonneg
    have span_nonneg : 0 ≤ dist first second := dist_nonneg
    rw [arrival_succ]
    simp only [timeline, unfolded]
    have up := dist_up start nonneg
    have down : dist ((start : ℂ) + pause * I) start = pause := by rw [dist_comm, up]
    have along_nonneg := within.1
    rw [polyline_skip (by rw [up]; push_cast; linarith), up,
      polyline_skip (by rw [down]; push_cast; linarith), down,
      polyline_skip (by rw [dist_along start span_nonneg]; push_cast; linarith),
      dist_along start span_nonneg]
    have argument : dist first second + arrival (second :: rest) index +
        2 * ((index + 1 : ℕ) : ℝ) * pause + along - pause - pause - dist first second =
          arrival (second :: rest) index + 2 * index * pause + along := by push_cast; ring
    rw [argument, later]
    ring

theorem timeline_zero (pause : ℝ) (points : List ℂ) :
    polyline (timeline pause 0 points) 0 = 0 := by
  cases points with
  | nil => rfl
  | cons first rest =>
    obtain ⟨tail, unfolded⟩ := timeline_cons pause 0 first rest
    rw [unfolded, polyline_zero]
    simp

/-- The polygon through `points` read at the clock: pauses `pause` at each point. -/
noncomputable def pausedPolyline (pause : ℝ) (points : List ℂ) (time : ℝ) : ℂ :=
  polyline points (polyline (timeline pause 0 points) time).re

theorem pausedPolyline_lipschitz (pause : ℝ) (points : List ℂ) :
    LipschitzWith 1 (pausedPolyline pause points) := by
  have clock : LipschitzWith 1 fun time => (polyline (timeline pause 0 points) time).re := by
    refine LipschitzWith.of_dist_le_mul fun early late => ?_
    rw [Real.dist_eq, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← Complex.dist_eq]
    simpa using (polyline_lipschitz (timeline pause 0 points)).dist_le_mul early late
  have composed := (polyline_lipschitz points).comp clock
  rw [one_mul] at composed
  exact composed

theorem pausedPolyline_zero (pause : ℝ) (points : List ℂ) :
    pausedPolyline pause points 0 = points.headD 0 := by
  cases points with
  | nil => rfl
  | cons first rest => simp [pausedPolyline, timeline_zero, polyline_zero]

/-- During its pause, the walk stands at the point. -/
theorem pausedPolyline_at {pause : ℝ} (nonneg : 0 ≤ pause) {points : List ℂ} {index : ℕ}
    (inside : index < points.length) {along : ℝ} (within : along ∈ Set.Icc 0 pause) :
    pausedPolyline pause points (arrival points index + 2 * index * pause + along) =
      points[index] := by
  rw [pausedPolyline, timeline_pause nonneg 0 points index inside along within, zero_add,
    polyline_arrival points index inside]

end BellmanForest
