/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Metric.PathEdges
public import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Metric.Tie
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.RayGlue
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.AssumptionA1
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsGeodesic

/-!
# Positive weights and unique geodesics

Almost surely every weight is positive, and distinct simple paths with the same endpoints have
different costs; with positive weights geodesic walks are paths, so geodesics are unique.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R418

open AhlbergHoffman

/-- The edges of a walk, as elements of `Edge`. -/
def edgeList {u v : ℤ × ℤ} (p : grid.Walk u v) : List Edge :=
  p.darts.map fun t => ⟨t.edge, t.edge_mem⟩

theorem walkCost_eq_sum_edgeList (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p = ((edgeList p).map ω).sum := by
  simp [walkCost, edgeList, List.map_map, Function.comp_def]

theorem edgeList_nodup {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : p.IsPath) :
    (edgeList p).Nodup := by
  classical
  have h : ((edgeList p).map Subtype.val) = p.edges := by
    simp [edgeList, SimpleGraph.Walk.edges, List.map_map, Function.comp_def]
  exact List.Nodup.of_map Subtype.val (h ▸ hp.isTrail.edges_nodup)

theorem walkCost_eq_sum_toFinset (ω : Config) {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : p.IsPath) :
    walkCost ω p = ∑ f ∈ (edgeList p).toFinset, ω f := by
  classical
  rw [walkCost_eq_sum_edgeList, List.sum_toFinset _ (edgeList_nodup hp)]

theorem edgeList_toFinset_ne {u v : ℤ × ℤ} {p q : grid.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hne : p ≠ q) : ∃ e : Edge, (e ∈ (edgeList p).toFinset ∧ e ∉ (edgeList q).toFinset) ∨
      (e ∈ (edgeList q).toFinset ∧ e ∉ (edgeList p).toFinset) := by
  classical
  by_contra hcon
  have h1 : ∀ f, f ∈ edgeList p → f ∈ edgeList q := fun f hf => by
    by_contra h
    exact hcon ⟨f, Or.inl ⟨by simpa using hf, by simpa using h⟩⟩
  have h2 : ∀ f, f ∈ edgeList q → f ∈ edgeList p := fun f hf => by
    by_contra h
    exact hcon ⟨f, Or.inr ⟨by simpa using hf, by simpa using h⟩⟩
  apply hne
  refine eq_of_edges_toFinset_eq p q hp hq ?_
  have key : ∀ (r : grid.Walk u v) (x : Sym2 (ℤ × ℤ)),
      x ∈ r.edges ↔ ∃ f ∈ edgeList r, f.val = x := by
    intro r x
    simp [edgeList, SimpleGraph.Walk.edges, List.mem_map]
  ext x
  simp only [List.mem_toFinset, key]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, h1 f hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, h2 f hf, rfl⟩

theorem ae_forall_walkCost_ne (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0) (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q := by
  classical
  rw [ae_all_iff]; intro u
  rw [ae_all_iff]; intro v
  rw [ae_all_iff]; intro p
  rw [ae_all_iff]; intro q
  by_cases h : p.IsPath ∧ q.IsPath ∧ p ≠ q
  · obtain ⟨hp, hq, hne⟩ := h
    obtain ⟨e, he⟩ := edgeList_toFinset_ne hp hq hne
    have h0 : P {ω | walkCost ω p = walkCost ω q} = 0 := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa only [walkCost_eq_sum_toFinset _ hp, walkCost_eq_sum_toFinset _ hq] using
          measure_sum_eq_sum_eq_zero F hF P hP _ _ e h1 h2
      · have := measure_sum_eq_sum_eq_zero F hF P hP _ _ e h1 h2
        simpa only [walkCost_eq_sum_toFinset _ hp, walkCost_eq_sum_toFinset _ hq, eq_comm] using
          this
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω _ _ _ using hω
  · exact Filter.Eventually.of_forall fun ω hp hq hne => absurd ⟨hp, hq, hne⟩ h

theorem ae_forall_pos (F : Measure ℝ≥0)
    (hF : ∀ x : ℝ≥0, F {x} = 0) (P : Measure Config)
    (hP : IsIIDWeights P F) : ∀ᵐ ω ∂P, ∀ e : Edge, 0 < ω e := by
  rw [ae_all_iff]; intro e
  have h0 : P {ω | ω e = 0} = 0 := by
    have := (hP.2 e).map_eq
    have h := congrArg (fun m : Measure ℝ≥0 => m {0}) this
    simp only [Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton _), hF] at h
    exact h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  exact pos_iff_ne_zero.2 hω

end AhlbergHoffman.R418
