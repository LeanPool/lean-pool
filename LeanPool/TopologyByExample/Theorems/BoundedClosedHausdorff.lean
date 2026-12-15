/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hausdorff metric on nonempty bounded closed subsets

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Metric TopologicalSpace Bornology
namespace TopologyByExample.BoundedClosedHausdorff

variable (X : Type*) [MetricSpace X]

/-- All nonempty bounded closed subsets, without a compactness assumption. -/
def Space := {s : Closeds X // (s : Set X).Nonempty ∧ IsBounded (s : Set X)}

variable {X}

/-- The underlying subset. -/
def carrier (s : Space X) : Set X := s.val

/-- Hausdorff extended distance is finite on this carrier. -/
theorem finite_distance (s t : Space X) : hausdorffEDist (carrier s) (carrier t) ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded s.property.1 t.property.1
    s.property.2 t.property.2

/-- The restriction of the Hausdorff extended metric to the exact source carrier. -/
instance : EMetricSpace (Space X) := inferInstanceAs (EMetricSpace
  {s : Closeds X // (s : Set X).Nonempty ∧ IsBounded (s : Set X)})

/-- Finiteness makes the restricted extended metric a metric. -/
instance : MetricSpace (Space X) := EMetricSpace.toMetricSpace finite_distance

/-- Its distance is the Hausdorff distance between the underlying sets. -/
theorem dist_eq (s t : Space X) : dist s t = hausdorffDist (carrier s) (carrier t) := rfl

/-- The directed distance between two nonempty bounded closed sets. -/
def directed (s t : Space X) : ℝ := sSup ((fun x ↦ infDist x (carrier t)) '' carrier s)

/-- The directed-distance supremum is over a bounded set. -/
theorem directed_bddAbove (s t : Space X) :
    BddAbove ((fun x ↦ infDist x (carrier t)) '' carrier s) := by
  refine ⟨hausdorffDist (carrier s) (carrier t), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact infDist_le_hausdorffDist_of_mem hx (finite_distance s t)

/-- Each point-to-set distance is bounded by the directed distance. -/
theorem infDist_le_directed (s t : Space X) {x : X} (hx : x ∈ carrier s) :
    infDist x (carrier t) ≤ directed s t :=
  le_csSup (directed_bddAbove s t) ⟨x, hx, rfl⟩

/-- The directed distance is nonnegative. -/
theorem directed_nonneg (s t : Space X) : 0 ≤ directed s t := by
  obtain ⟨x, hx⟩ := s.property.1
  exact infDist_nonneg.trans (infDist_le_directed s t hx)

/-- Each directed distance is bounded by Hausdorff distance. -/
theorem directed_le_distance (s t : Space X) : directed s t ≤ dist s t := by
  apply csSup_le (s.property.1.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact infDist_le_hausdorffDist_of_mem hx (finite_distance s t)

/-- The metric is exactly the maximum of the two directed distances. -/
theorem dist_eq_max (s t : Space X) : dist s t = max (directed s t) (directed t s) := by
  apply le_antisymm
  · apply hausdorffDist_le_of_infDist ((directed_nonneg s t).trans (le_max_left _ _))
    · intro x hx
      exact (infDist_le_directed s t hx).trans (le_max_left _ _)
    · intro x hx
      exact (infDist_le_directed t s hx).trans (le_max_right _ _)
  · exact max_le (directed_le_distance s t)
      (by simpa only [dist_comm] using directed_le_distance t s)

/-- Point-to-set distance has the exact infimum formula. -/
theorem infDist_formula (x : X) (s : Space X) :
    infDist x (carrier s) = ⨅ y : carrier s, dist x y := infDist_eq_iInf

/-- The complete supremum-of-infima formula for the source metric. -/
theorem dist_formula (s t : Space X) :
    dist s t = max
      (sSup ((fun x : X ↦ ⨅ y : carrier t, dist x (y : X)) '' carrier s))
      (sSup ((fun y : X ↦ ⨅ x : carrier s, dist y (x : X)) '' carrier t)) := by
  simp only [dist_eq_max, directed, infDist_eq_iInf]

/-- An empty ambient space has an empty hyperspace. -/
instance [IsEmpty X] : IsEmpty (Space X) := ⟨fun s ↦ by
  obtain ⟨x, _⟩ := s.property.1
  exact isEmptyElim x⟩

end TopologyByExample.BoundedClosedHausdorff
