/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The local certificate bounds the full strip distance by testing the first boundary hit. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corCoarse_le_timeIn_of_forall_walkCost {A : Set (Edge 1)} {ω : Config 1}
    {x y : Vertex 1} {t : ℝ}
    (h : ∀ γ : (latticeGraph 1).Walk x y, corWalkIn A γ → t ≤ (walkCost ω γ : ℝ)) :
    (t : EReal) ≤ (corTimeIn A ω x y : EReal) := by
  by_cases ht : 0 ≤ t
  · have heq : (ENNReal.ofReal t : EReal) = (t : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
    rw [← heq]
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    refine le_iInf₂ fun γ hγ => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h γ hγ)
  · exact (EReal.coe_nonpos.mpr (le_of_not_ge ht)).trans (EReal.coe_ennreal_nonneg _)

private theorem corCoarse_cons_walkIn {A : Set (Edge 1)} {k : ℤ} {p x z y : Vertex 1}
    {s : ℕ} (a : (latticeGraph 1).Adj x z) {γ : (latticeGraph 1).Walk z y}
    (ha : (⟨s(x, z), a⟩ : Edge 1) ∈ A)
    (hx : x ∈ corBox k p s) (hz : z ∈ corBox k p s)
    (hγ : corWalkIn (A ∩ corInternalEdges (corBox k p s)) γ) :
    corWalkIn (A ∩ corInternalEdges (corBox k p s)) (γ.cons a) := by
  intro d hd
  rw [Walk.darts_cons, List.mem_cons] at hd
  rcases hd with rfl | hd
  · refine ⟨ha, fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hx
    · exact hz
  · exact hγ d hd

private theorem corCoarse_walkIn_or_boundary {A : Set (Edge 1)} {k : ℤ} (hk : |k| ≤ 1)
    (ω : Config 1) {p x y : Vertex 1} {s : ℕ} (γ : (latticeGraph 1).Walk x y)
    (hx : x ∈ corBox k p s) (hγ : corWalkIn A γ) :
    corWalkIn (A ∩ corInternalEdges (corBox k p s)) γ ∨
      ∃ (z : Vertex 1) (δ : (latticeGraph 1).Walk x z), corRadius k (z - p) = s ∧
        corWalkIn (A ∩ corInternalEdges (corBox k p s)) δ ∧ walkCost ω δ ≤ walkCost ω γ := by
  induction γ with
  | nil => exact Or.inl (corWalkIn.nil _ _)
  | @cons x z y a γ ih =>
    by_cases hboundary : corRadius k (x - p) = s
    · exact Or.inr ⟨x, .nil, hboundary, corWalkIn.nil _ _, zero_le⟩
    have hrad := corCoarse_radius_sub_le_add k p x z
    rw [corRadius_eq_one_of_adj hk a] at hrad
    have hx' : corRadius k (x - p) ≤ s := hx
    have hz : z ∈ corBox k p s := show corRadius k (z - p) ≤ s by omega
    have ha : (⟨s(x, z), a⟩ : Edge 1) ∈ A :=
      hγ ⟨(x, z), a⟩ (List.mem_cons_self ..)
    have htail : corWalkIn A γ := fun d hd => hγ d (List.mem_cons_of_mem _ hd)
    rcases ih hz htail with hstay | ⟨v, δ, hv, hδ, hcost⟩
    · exact Or.inl (corCoarse_cons_walkIn a ha hx hz hstay)
    · refine Or.inr ⟨v, δ.cons a, hv, corCoarse_cons_walkIn a ha hx hz hδ, ?_⟩
      rw [walkCost_cons, walkCost_cons]
      exact add_le_add_right hcost _

theorem corCoarse_time_bounds {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ} {K : ℕ}
    {ω : Config 1} {p : Vertex 1} {r : ℕ} (hk : |k| ≤ 1) (hK : 2 ≤ K) (_hr : 1 ≤ r)
    (h : corCoarse μ k N ε C K ω p r)
    {x y : Vertex 1} (hx : x ∈ corBox k p r) (hy : y ∈ corBox k p r)
    (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y) :
    ((μ.val (point (y - x)) - ε * r : ℝ) : EReal) ≤ (corTime k 0 N ω x y : EReal) ∧
    corTime k 0 N ω x y ≤ ENNReal.ofReal (C * r) := by
  let A := corStripEdges k 0 N
  let B := A ∩ corInternalEdges (corBox k p (K * r))
  have hnil : corTimeIn B ω x x ≤ 0 := corTimeIn_le_walkCost ω (corWalkIn.nil B x)
  have ht := (h.1.1 x hx x hx).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hnil)
  have hεr : 0 ≤ ε * (r : ℝ) := by
    exact neg_nonpos.mp (by simpa only [sub_self, point_zero, map_zero, EReal.coe_ennreal_zero,
      zero_sub, EReal.coe_nonpos] using ht)
  have hx' := corCoarse_box_mono (Nat.le_mul_of_pos_left r (by omega : 0 < K)) hx
  refine ⟨corCoarse_le_timeIn_of_forall_walkCost (A := A) (ω := ω) ?_,
    (corTimeIn_anti Set.inter_subset_left ω x y).trans (h.2 x hx y hy hxs hys)⟩
  intro γ hγ
  apply EReal.coe_le_coe_iff.mp
  change _ ≤ (((walkCost ω γ : ℝ≥0∞) : EReal))
  rcases corCoarse_walkIn_or_boundary hk ω γ hx' hγ with hγ' | ⟨z, δ, hz, hδ, hcost⟩
  · exact (h.1.1 x hx y hy).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ'))
  · exact (EReal.coe_le_coe_iff.mpr (sub_le_self _ hεr)).trans
      ((h.1.2 x hx z hz x hx y hy).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        ((corTimeIn_le_walkCost ω hδ).trans (ENNReal.coe_le_coe.mpr hcost))))

end FPPLattice
