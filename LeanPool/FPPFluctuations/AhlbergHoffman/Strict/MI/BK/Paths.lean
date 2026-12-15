/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Config
public import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Metric.Unique

/-!
# BK for strict cheap paths under arbitrary iid laws

Repeated edges are allowed in the input walks: loop erasure reduces cost and preserves edge
disjointness. No moment, atomlessness, geodesic-existence or shape assumption is used. The
increasing finite-witness exhaustion includes all finite paths.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BK

open R413 R418

/-- The finite edge set traversed by a walk. -/
def walkEdges {u v : ℤ × ℤ} (p : grid.Walk u v) : Finset Edge :=
  (edgeList p).toFinset

theorem walkEdges_bypass_subset {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkEdges p.bypass ⊆ walkEdges p := by
  classical
  intro e he
  exact List.mem_toFinset.2 ((p.darts_bypass_sublist_darts.map
    (fun d => (⟨d.edge, d.edge_mem⟩ : Edge))).subset (List.mem_toFinset.1 he))

theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le

/-- Edge-set witnesses of simple paths with a fixed strict threshold. -/
def walkWitnesses (x y : ℤ × ℤ) (s : ℝ) : Set (Finset Edge × ℝ) :=
  {w | ∃ p : grid.Walk x y, p.IsPath ∧ w = (walkEdges p, s)}

theorem countable_walkWitnesses (x y : ℤ × ℤ) (s : ℝ) :
    (walkWitnesses x y s).Countable := by
  apply (Set.countable_range (fun W : Finset Edge => (W, s))).mono
  rintro w ⟨p, _, rfl⟩
  exact ⟨walkEdges p, rfl⟩

theorem pathEvent_walkWitnesses_subset (x y : ℤ × ℤ) (s : ℝ) :
    pathEvent (walkWitnesses x y s) ⊆ {ω | (passageTime ω x y : ℝ) < s} := by
  rintro ω ⟨w, ⟨p, hp, rfl⟩, hs⟩
  have hc : (walkCost ω p : ℝ) = ∑ e ∈ walkEdges p, (ω e : ℝ) := by
    rw [walkCost_eq_sum_toFinset ω hp, NNReal.coe_sum]
    rfl
  exact (show (passageTime ω x y : ℝ) ≤ walkCost ω p from
    NNReal.coe_le_coe.2 (Glue.passageTime_le ω p)).trans_lt (hc.trans_lt hs)

/-- Strict weighted BK for arbitrary finite families of pairs, including atoms
and repeated events. Walks in the event may repeat edges or vertices. -/
theorem measure_exists_disjoint_walks_lt_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {q : ℕ}
    (x y : Fin q → ℤ × ℤ) (s : Fin q → ℝ) :
    P {ω | ∃ p : ∀ k, grid.Walk (x k) (y k),
      Pairwise (fun k l => Disjoint (walkEdges (p k)) (walkEdges (p l))) ∧
      ∀ k, (walkCost ω (p k) : ℝ) < s k} ≤
      ∏ k, P {ω | (passageTime ω (x k) (y k) : ℝ) < s k} := by
  classical
  let Ps k := walkWitnesses (x k) (y k) (s k)
  have hsub : {ω | ∃ p : ∀ k, grid.Walk (x k) (y k),
      Pairwise (fun k l => Disjoint (walkEdges (p k)) (walkEdges (p l))) ∧
      ∀ k, (walkCost ω (p k) : ℝ) < s k} ⊆ disjPathEvent Ps := by
    rintro ω ⟨p, hd, hs⟩
    refine ⟨fun k => (walkEdges (p k).bypass, s k),
      fun k => ⟨(p k).bypass, (p k).bypass_isPath, rfl⟩,
      fun k l hkl => (hd hkl).mono (walkEdges_bypass_subset (p k))
        (walkEdges_bypass_subset (p l)), fun k => ?_⟩
    have hc : (walkCost ω (p k).bypass : ℝ) =
        ∑ e ∈ walkEdges (p k).bypass, (ω e : ℝ) := by
      rw [walkCost_eq_sum_toFinset ω (p k).bypass_isPath, NNReal.coe_sum]
      rfl
    rw [← hc]
    exact (show (walkCost ω (p k).bypass : ℝ) ≤ walkCost ω (p k) from
      NNReal.coe_le_coe.2 (walkCost_bypass_le ω (p k))).trans_lt (hs k)
  exact (measure_mono hsub).trans
    ((measure_disjPathEvent_le_countable hP Ps
      (fun k => countable_walkWitnesses (x k) (y k) (s k))).trans
      (Finset.prod_le_prod fun k _ => measure_mono
        (pathEvent_walkWitnesses_subset (x k) (y k) (s k))))

end AhlbergHoffman.Strict.BK
