/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Balls
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe

/-! Bounded arrival times reach finitely many strip edges, whereas the strip itself has infinitely
many edges. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem stripEdgeSet_infinite {a b : ℤ} (hab : a + 2 ≤ b) : (stripEdgeSet a b).Infinite := by
  let u (j : ℤ) : Vertex 1 := (a, fun _ => j)
  let v (j : ℤ) : Vertex 1 := (a + 1, fun _ => j)
  let e (j : ℤ) : Edge 1 := ⟨s(u j, v j), by
    change (latticeGraph 1).Adj (u j) (v j)
    convert latticeGraph_adj_add_longitudinal (u j) using 1
    exact Prod.ext rfl (funext fun _ => (add_zero j).symm)⟩
  apply Set.infinite_of_injective_forall_mem (f := e)
  · intro j k h
    have hs : s(u j, v j) = s(u k, v k) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨hj, _⟩ | ⟨hj, _⟩
    · exact congrArg (fun z : Vertex 1 => z.2 0) hj
    · have h' : a = a + 1 := congrArg Prod.fst hj
      omega
  · intro j
    refine ⟨fun x hx => ?_, ?_⟩
    · change x ∈ s(u j, v j) at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · change a ≤ a ∧ a ≤ b
        omega
      · change a ≤ a + 1 ∧ a + 1 ≤ b
        omega
    · rintro ⟨c, _, hc⟩
      have h₁ : a = c := hc (u j) (Sym2.mem_mk_left _ _)
      have h₂ : a + 1 = c := hc (v j) (Sym2.mem_mk_right _ _)
      omega

theorem exploration_finite_incident_edges {V : Set (Vertex 1)} (hV : V.Finite) :
    {e : Edge 1 | ∃ x ∈ V, x ∈ (e : Sym2 (Vertex 1))}.Finite := by
  classical
  have hf : (⋃ x ∈ V, (latticeGraph 1).incidenceSet x).Finite :=
    hV.biUnion fun x _ => by
      rw [← coe_incidenceFinset]
      exact Finset.finite_toSet _
  refine (hf.preimage Subtype.val_injective.injOn).subset ?_
  rintro e ⟨x, hx, he⟩
  exact Set.mem_biUnion hx ⟨e.property, he⟩

theorem exists_offerTime_eq_walkCost {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Finset (Vertex 1)) (hS : S.Nonempty) (hstrip : ∀ s ∈ S, InStrip a b s)
    (o : Vertex 1 → ℝ) {x : Vertex 1} (hx : InStrip a b x) :
    ∃ s ∈ S, ∃ p : (latticeGraph 1).Walk s x, IsStripWalk a b p ∧ p.IsPath ∧
      offerTime a b ω S o x = ((o s + (walkCost ω p : ℝ) : ℝ) : EReal) := by
  obtain ⟨s, hs, he⟩ := exists_offerTime_eq_coe hab ω S hS hstrip o hx
  obtain ⟨p, hp, hpath, hcost⟩ := hgeo s x (hstrip s hs) hx
  exact ⟨s, hs, p, hp, hpath, by rw [he, ← hcost, ENNReal.coe_toReal]⟩

private theorem exploration_finite_cheap_endpoints {ω : Config 1} {s : ℝ} (hs : 0 < s)
    (u : Vertex 1)
    (hω : ∀ᶠ n in atTop, ∀ (v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      p.IsPath → n ≤ p.length → s * n ≤ walkCost ω p) (t : ℝ) :
    {v | ∃ p : (latticeGraph 1).Walk u v, p.IsPath ∧ (walkCost ω p : ℝ) ≤ t}.Finite := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (t / s)
  let n := max n₀ n₁
  have htn : t < s * n := by
    have hh : t / s < (n : ℝ) := hn₁.trans_le (by exact_mod_cast le_max_right n₀ n₁)
    simpa only [mul_comm] using (div_lt_iff₀ hs).mp hh
  refine (Infra.Percolation.finite_setOf_dist_le (Infra.Percolation.latticeGraph_connected 1) u
    n).subset ?_
  rintro v ⟨p, hp, ht⟩
  have hlen : p.length < n := by
    by_contra! h
    exact htn.not_ge ((hn₀ n (le_max_left _ _) v p hp h).trans ht)
  exact (SimpleGraph.dist_le p).trans hlen.le

theorem ae_exploration_finite_offer_balls (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {a b : ℤ} (hab : a + 2 ≤ b) :
    ∀ᵐ ω ∂P, ∀ (S : Finset (Vertex 1)), (∀ s ∈ S, InStrip a b s) →
      ∀ (o : Vertex 1 → ℝ) (t : ℝ),
        {x | InStrip a b x ∧ offerTime a b ω S o x ≤ (t : EReal)}.Finite := by
  obtain ⟨s, C, hs, hC, hK⟩ := measure_exists_isPath_walkCost_lt_le (m := 1) le_rfl F h0
  filter_upwards [Infra.Geodesics.ae_eventually_le_walkCost_of_kesten hC hK P hP,
    ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F h0 P hP] with ω hω hgeo S hS o t
  classical
  by_cases hn : S.Nonempty
  · have hb : (⋃ u ∈ (S : Set (Vertex 1)),
        {v | ∃ p : (latticeGraph 1).Walk u v, p.IsPath ∧ (walkCost ω p : ℝ) ≤ t - o u}).Finite :=
      S.finite_toSet.biUnion fun u _ => exploration_finite_cheap_endpoints hs u (hω u) _
    refine hb.subset fun x hx => ?_
    obtain ⟨u, hu, p, _, hp, he⟩ :=
      exists_offerTime_eq_walkCost hab ω (hgeo a b hab) S hn hS o hx.1
    have ht := hx.2
    rw [he, EReal.coe_le_coe_iff] at ht
    exact mem_biUnion hu ⟨p, hp, le_sub_iff_add_le.mpr (by simpa only [add_comm] using ht)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    refine finite_empty.subset fun x hx => ?_
    have ht := hx.2
    simp [offerTime, (EReal.coe_lt_top t).not_ge] at ht

end FPPLattice
