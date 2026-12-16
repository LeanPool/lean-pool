/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Polygonal plans walked at unit speed

The polygon through a list of points, walked at unit speed from time 0 and
held still at both ends, is a 1-Lipschitz plan reaching its `index`-th point
at the arc length of the prefix ending there. A 1-Lipschitz plan visits points
met at nondecreasing times along a polygon no longer than the elapsed time.
-/

@[expose] public section


namespace BellmanForest

/-- Sum of the distances between consecutive points. -/
noncomputable def chordLength : List ℂ → ℝ
  | first :: second :: rest => dist first second + chordLength (second :: rest)
  | _ => 0

/-- Arc length `along` clamped to the segment of length `span`. -/
noncomputable def clampTo (span along : ℝ) : ℝ := max 0 (min along span)

/-- The point at arc length `along` from `start` towards `finish`, held at the
ends. -/
noncomputable def segmentPoint (start finish : ℂ) (along : ℝ) : ℂ :=
  start + ((clampTo (dist start finish) along / dist start finish : ℝ) : ℂ) * (finish - start)

/-- The polygon through `points` walked at unit speed from time 0. Past the
first segment, the rest of the polygon is walked from time `dist first second`
on; before, it is held at its first point `second`. -/
noncomputable def polyline : List ℂ → ℝ → ℂ
  | [] => fun _ => 0
  | [point] => fun _ => point
  | first :: second :: rest => fun time =>
      segmentPoint first second time +
        (polyline (second :: rest) (max time (dist first second) - dist first second) - second)

/-- Arc length at which the polygon reaches its `index`-th point. -/
noncomputable def arrival (points : List ℂ) (index : ℕ) : ℝ :=
  chordLength (points.take (index + 1))

theorem chordLength_nonneg : ∀ points : List ℂ, 0 ≤ chordLength points
  | [] | [_] => le_rfl
  | _ :: second :: rest => add_nonneg dist_nonneg (chordLength_nonneg (second :: rest))

theorem chordLength_take_le : ∀ (points : List ℂ) (count : ℕ),
    chordLength (points.take count) ≤ chordLength points
  | [], _ | [_], 0 | [_], _ + 1 => by simp [chordLength]
  | _ :: _ :: _, 0 | _ :: _ :: _, 1 => by
    simpa [chordLength] using add_nonneg dist_nonneg (chordLength_nonneg _)
  | first :: second :: rest, count + 2 => by
    simpa [chordLength] using chordLength_take_le (second :: rest) (count + 1)

theorem arrival_mem (points : List ℂ) (index : ℕ) :
    arrival points index ∈ Set.Icc 0 (chordLength points) :=
  ⟨chordLength_nonneg _, chordLength_take_le _ _⟩

theorem segmentPoint_start (start finish : ℂ) : segmentPoint start finish 0 = start := by
  simp [segmentPoint, clampTo, dist_nonneg]

theorem segmentPoint_finish (start finish : ℂ) {along : ℝ} (beyond : dist start finish ≤ along) :
    segmentPoint start finish along = finish := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist start finish) with same | apart
  · obtain rfl := dist_eq_zero.mp same.symm
    simp [segmentPoint]
  · simp only [segmentPoint, clampTo, min_eq_right beyond, max_eq_right apart.le,
      div_self apart.ne', Complex.ofReal_one, one_mul, add_sub_cancel]

theorem polyline_zero : ∀ (first : ℂ) (rest : List ℂ), polyline (first :: rest) 0 = first
  | _, [] => rfl
  | first, second :: rest => by
    simp only [polyline, max_eq_right dist_nonneg, sub_self, polyline_zero, segmentPoint_start,
      add_zero]

theorem polyline_arrival : ∀ (points : List ℂ) (index : ℕ) (inside : index < points.length),
    polyline points (arrival points index) = points[index]
  | first :: rest, 0, _ => by simpa [arrival, chordLength] using polyline_zero first rest
  | first :: second :: rest, index + 1, inside => by
    have reached := polyline_arrival (second :: rest) index (by simpa using inside)
    have beyond : dist first second ≤ dist first second + arrival (second :: rest) index :=
      le_add_of_nonneg_right (arrival_mem _ _).1
    simp only [arrival, List.take_succ_cons, chordLength] at reached beyond ⊢
    dsimp only [polyline]
    rw [segmentPoint_finish _ _ beyond, max_eq_left beyond, add_sub_cancel_left, reached]
    simp

theorem clampTo_mono {span first second : ℝ} (order : first ≤ second) :
    clampTo span first ≤ clampTo span second :=
  max_le_max le_rfl (min_le_min_right _ order)

theorem clampTo_add_excess (span along : ℝ) (span_nonneg : 0 ≤ span) :
    clampTo span along + (max along span - span) = max 0 along := by
  simp only [clampTo, max_def, min_def]
  split_ifs <;> linarith

/-- Clamping to the first segment and walking the rest share the elapsed time. -/
theorem clamp_add_excess {span : ℝ} (span_nonneg : 0 ≤ span) {first second : ℝ}
    (order : first ≤ second) :
    |clampTo span second - clampTo span first| +
        |(max second span - span) - (max first span - span)| ≤ |second - first| := by
  have clamped := clampTo_mono (span := span) order
  have excess : max first span - span ≤ max second span - span :=
    sub_le_sub_right (max_le_max_right _ order) _
  have total := clampTo_add_excess span first span_nonneg
  have total' := clampTo_add_excess span second span_nonneg
  rw [abs_of_nonneg (sub_nonneg.mpr clamped), abs_of_nonneg (sub_nonneg.mpr excess),
    abs_of_nonneg (sub_nonneg.mpr order)]
  have : max 0 second - max 0 first ≤ second - first := by
    simp only [max_def]
    split_ifs <;> linarith
  linarith

theorem segmentPoint_dist (start finish : ℂ) (first second : ℝ) :
    dist (segmentPoint start finish first) (segmentPoint start finish second) ≤
      |clampTo (dist start finish) first - clampTo (dist start finish) second| := by
  set span := dist start finish
  have difference : segmentPoint start finish first - segmentPoint start finish second =
      (((clampTo span first - clampTo span second) / span : ℝ) : ℂ) * (finish - start) := by
    simp only [segmentPoint, span]
    push_cast
    ring
  rw [Complex.dist_eq, difference, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm,
    dist_comm, abs_div, abs_of_nonneg (dist_nonneg : 0 ≤ span)]
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ span) with same | apart
  · rw [← same]
    simp
  · rw [div_mul_cancel₀ _ apart.ne']

theorem polyline_lipschitz : ∀ points : List ℂ, LipschitzWith 1 (polyline points)
  | [] => LipschitzWith.const' 0
  | [point] => LipschitzWith.const' point
  | first :: second :: rest => by
    refine LipschitzWith.of_dist_le_mul fun early late => ?_
    wlog order : early ≤ late generalizing early late
    · rw [dist_comm, dist_comm early]
      exact this late early (le_of_not_ge order)
    set span := dist first second
    have rest_close := (polyline_lipschitz (second :: rest)).dist_le_mul
      (max early span - span) (max late span - span)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at rest_close ⊢
    dsimp only [polyline]
    calc dist (segmentPoint first second early +
            (polyline (second :: rest) (max early span - span) - second))
          (segmentPoint first second late +
            (polyline (second :: rest) (max late span - span) - second))
        ≤ dist (segmentPoint first second early) (segmentPoint first second late) +
            dist (polyline (second :: rest) (max early span - span))
              (polyline (second :: rest) (max late span - span)) := by
          refine (dist_add_add_le _ _ _ _).trans_eq ?_
          rw [dist_sub_right]
      _ ≤ |clampTo span late - clampTo span early| +
            |(max late span - span) - (max early span - span)| := by
          have segment_close := segmentPoint_dist first second early late
          rw [abs_sub_comm] at segment_close rest_close
          exact add_le_add segment_close rest_close
      _ ≤ |late - early| := clamp_add_excess dist_nonneg order
      _ = |early - late| := abs_sub_comm _ _

/-- A 1-Lipschitz plan visits points met at nondecreasing times, from `start`
to `finish`, along a polygon at most `finish - start` long. -/
theorem chordLength_map_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) :
    ∀ {start : ℝ} {times : List ℝ}, (start :: times).IsChain (· ≤ ·) → ∀ {finish : ℝ},
      (∀ time ∈ times, time ≤ finish) → start ≤ finish →
        chordLength ((start :: times).map γ) ≤ finish - start
  | start, [], _, finish, _, ordered => by simpa [chordLength] using ordered
  | start, time :: rest, chain, finish, bounded, _ => by
    obtain _ | _ | ⟨first_order, rest_chain⟩ := chain
    have step := lipschitz.dist_le_mul start time
    have later := chordLength_map_le lipschitz rest_chain
      (fun other member => bounded other (List.mem_cons_of_mem _ member))
      (bounded time List.mem_cons_self)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm start,
      abs_of_nonneg (sub_nonneg.mpr first_order)] at step
    simp only [List.map_cons, chordLength] at later ⊢
    linarith

end BellmanForest
