/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Additivity of row and gap costs, with box exclusion on the complementary intervals. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem hit_visits_of_darts_subset {L : ℕ} {box : Set (Vertex 1)}
    {u v u' v' : Vertex 1} {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk u' v'}
    (h : p.darts ⊆ q.darts) (hp : VisitsBox L box p) : VisitsBox L box q := by
  obtain ⟨d, hd, he⟩ := hp
  exact ⟨d, h hd, he⟩

/-- The gap `[c,d]` is box-free if it lies before the first visiting dart, or after the last. -/
theorem hit_no_visit_on_complement {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a b c d : ℕ}
    (hpre : ¬ VisitsBox L box (p.take a)) (hpost : ¬ VisitsBox L box (p.drop b))
    (hdisj : d ≤ a ∨ b ≤ c) :
    ¬ VisitsBox L box ((p.drop c).take (d - c)) := by
  intro hvis
  rcases hdisj with h | h
  · apply hpre (hit_visits_of_darts_subset ?_ hvis)
    rw [Walk.darts_take, Walk.darts_drop, Walk.darts_take]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hc := hi
    simp only [List.length_take, List.length_drop] at hc
    have hj : c + i < (p.darts.take a).length := by simp only [List.length_take]; omega
    simpa only [List.getElem_take, List.getElem_drop] using
      (List.getElem_mem hj : getElem (p.darts.take a) (c + i) hj ∈ p.darts.take a)
  · apply hpost (hit_visits_of_darts_subset ?_ hvis)
    rw [Walk.darts_take, Walk.darts_drop, Walk.darts_drop]
    have hdrop : p.darts.drop c = (p.darts.drop b).drop (c - b) := by
      rw [List.drop_drop, Nat.add_sub_of_le h]
    rw [hdrop]
    exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset

/-- A box omitted by the entire walk is omitted by each gap. -/
theorem hit_no_visit_on_slice {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a b : ℕ) (h : ¬ VisitsBox L box p) :
    ¬ VisitsBox L box ((p.drop a).take (b - a)) := by
  intro hv
  apply h (hit_visits_of_darts_subset ?_ hv)
  rw [Walk.darts_take, Walk.darts_drop]
  exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset

private theorem hit_drop_cost_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {a b : ℕ} (h : a ≤ b) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (p.drop a) =
      segmentReduced μ t ω p a b +
        reducedCost μ t (deriv (slopeCost μ) t) ω (p.drop b) := by
  have heq := compact_reducedCost_split μ t ω p h
  have ha := compact_reducedCost_split μ t ω p (Nat.le_refl a)
  have hz : segmentReduced μ t ω p a a = 0 := by
    simp [segmentReduced, segmentCost, tangentLine]
  rw [hz, add_zero] at ha
  linarith only [heq, ha]

/-- Splitting a segment at an intermediate vertex preserves the sum of reduced costs. -/
theorem hit_segmentReduced_add (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segmentReduced μ t ω p a c =
      segmentReduced μ t ω p a b + segmentReduced μ t ω p b c := by
  linarith only [hit_drop_cost_split μ t ω p hab, hit_drop_cost_split μ t ω p hbc,
    hit_drop_cost_split μ t ω p (hab.trans hbc)]

/-- Removing two ordered row segments leaves three gaps. A missing row can be assigned a
zero-length interval, so this identity also covers a partial set of visits. -/
theorem hit_partition_two_rows (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) {lo a b c d hi : ℕ}
    (hla : lo ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdh : d ≤ hi) :
    segmentReduced μ t ω p lo hi =
      (segmentReduced μ t ω p a b + segmentReduced μ t ω p c d) +
        (segmentReduced μ t ω p lo a + segmentReduced μ t ω p b c +
          segmentReduced μ t ω p d hi) := by
  rw [hit_segmentReduced_add μ t ω p hla (hab.trans (hbc.trans (hcd.trans hdh))),
    hit_segmentReduced_add μ t ω p hab (hbc.trans (hcd.trans hdh)),
    hit_segmentReduced_add μ t ω p hbc (hcd.trans hdh),
    hit_segmentReduced_add μ t ω p hcd hdh]
  ring

end FPPCurvature
