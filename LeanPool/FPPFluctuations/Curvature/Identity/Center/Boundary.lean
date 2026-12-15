/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Extending a portion whose first or last visit is allowed to be inside a neighboring layer. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem center_append_overlapping {L : ℕ} {a b k : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : IsLayeredWalk L a (k + 1) p) (hq : IsLayeredWalk L k b q)
    (ha : a ≤ k) (hb : k + 1 ≤ b) : IsLayeredWalk L a b (p.append q) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim ((hp.mono le_rfl hb).1 d) ((hq.mono ha le_rfl).1 d)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    intro i hi j hj
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    have hl := (hp.1 d hd).2.2
    have hr := (hq.1 e he).2.1
    omega

private theorem center_cutReduced_le_walk {L : ℕ} {a b y z : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z)} (hp : IsLayeredWalk L a b p) :
    cutReduced μ t L ω a b y z ≤ (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal) := by
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost ω hp)
  rw [EReal.coe_nnreal_eq_coe_real] at h
  unfold cutReduced reducedCost
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub h le_rfl

private theorem center_cutReduced_eq_inf {L : ℕ} {a b y z : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) :
    cutReduced μ t L ω a b y z =
      ⨅ (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z)) (_ : IsLayeredWalk L a b p),
        (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun p hp => center_cutReduced_le_walk μ t ω hp
  · let r := tangentLine μ t (deriv (slopeCost μ) t) (cutSite L b z - cutSite L a y)
    let x := ⨅ (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z))
      (_ : IsLayeredWalk L a b p), (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal)
    change x ≤ (layeredTime L a b ω y z : EReal) - (r : EReal)
    apply (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot r))
      (Or.inl (EReal.coe_ne_top r))).2
    have hx (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z)) (hp : IsLayeredWalk L a b
      p) :
        x + (r : EReal) ≤ ((walkCost ω p : ℝ≥0∞) : EReal) := by
      have h := add_le_add_left (iInf_le_of_le p (iInf_le _ hp) :
        x ≤ (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal)) (r : EReal)
      rw [EReal.coe_nnreal_eq_coe_real] at ⊢
      rw [← EReal.coe_add] at h
      change x + (r : EReal) ≤ (((walkCost ω p : ℝ) - r + r : ℝ) : EReal) at h
      simpa only [sub_add_cancel] using h
    by_cases h0 : x + (r : EReal) ≤ 0
    · exact h0.trans (EReal.coe_ennreal_nonneg _)
    · have hpos : 0 ≤ x + (r : EReal) := le_of_lt (lt_of_not_ge h0)
      rw [← EReal.coe_toENNReal hpos, EReal.coe_ennreal_le_coe_ennreal_iff]
      apply le_iInf₂
      intro p hp
      apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
      rw [EReal.coe_toENNReal hpos]
      exact hx p hp

/-- Lower comparison after extending the start across one extra layer. The portion starting at
cut `i` may use edges in layer `i - 1`. -/
theorem center_cutReduced_extend_left {L : ℕ} {i j y z w : ℤ} (hij : i ≤ j)
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {q : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j z)}
    (hq : IsLayeredWalk L (i - 1) j q) :
    cutReduced μ t L ω (i - 1) j w z ≤ cutReduced μ t L ω (i - 1) i w y +
      (reducedCost μ t (deriv (slopeCost μ) t) ω q : EReal) := by
  rw [center_cutReduced_eq_inf (a := i - 1) (b := i) (y := w) (z := y) μ t ω]
  let r := reducedCost μ t (deriv (slopeCost μ) t) ω q
  change _ ≤ _ + (r : EReal)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r))
    (Or.inl (EReal.coe_ne_top r))).1
  apply le_iInf₂
  intro p hp
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r))
    (Or.inl (EReal.coe_ne_top r))).2
  have happ := center_append_overlapping (k := i - 1)
    (by simpa only [sub_add_cancel] using hp) hq le_rfl (by omega)
  rw [← EReal.coe_add, ← reducedCost_append]
  exact center_cutReduced_le_walk μ t ω happ

/-- Lower comparison after extending the end across one extra layer. The portion ending at
cut `j` may use edges in layer `j`. -/
theorem center_cutReduced_extend_right {L : ℕ} {i j y z w : ℤ} (hij : i ≤ j)
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j z)}
    (hp : IsLayeredWalk L i (j + 1) p) :
    cutReduced μ t L ω i (j + 1) y w ≤ cutReduced μ t L ω j (j + 1) z w +
      (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal) := by
  rw [center_cutReduced_eq_inf (a := j) (b := j + 1) (y := z) (z := w) μ t ω]
  let r := reducedCost μ t (deriv (slopeCost μ) t) ω p
  change _ ≤ _ + (r : EReal)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r))
    (Or.inl (EReal.coe_ne_top r))).1
  apply le_iInf₂
  intro q hq
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r))
    (Or.inl (EReal.coe_ne_top r))).2
  rw [add_comm (reducedCost μ t (deriv (slopeCost μ) t) ω q : EReal),
    ← EReal.coe_add, ← reducedCost_append]
  exact center_cutReduced_le_walk μ t ω (center_append_overlapping hp hq hij le_rfl)

/-- Fixed-endpoint slack passes to the portion between two cut visits, including visits
before or after the directed transition. The prefix may use layer `i` and the suffix
may use layer `j - 1`. -/
theorem center_segment_slack {L : ℕ} {a i j b ya yi yj yb : ℤ}
    (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (p : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L i yi))
    (q : (latticeGraph 1).Walk (cutSite L i yi) (cutSite L j yj))
    (r : (latticeGraph 1).Walk (cutSite L j yj) (cutSite L b yb))
    (hp : IsLayeredWalk L a (i + 1) p) (hr : IsLayeredWalk L (j - 1) b r)
    (B : ℝ) (hslack : reducedCost μ t (deriv (slopeCost μ) t) ω ((p.append q).append r) ≤
      cutReduced μ t L ω a b ya yb + (B : EReal)) :
    reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ cutReduced μ t L ω i j yi yj + (B : EReal) := by
  rw [center_cutReduced_eq_inf μ t ω]
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot B))
    (Or.inl (EReal.coe_ne_top B))).1
  apply le_iInf₂
  intro q' hq'
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot B))
    (Or.inl (EReal.coe_ne_top B))).2
  have hpq := center_append_overlapping hp hq' hai (Int.add_one_le_iff.mpr hij)
  have happ := center_append_overlapping (k := j - 1)
    (by simpa only [sub_add_cancel] using hpq) hr (by omega) (by omega)
  have h := hslack.trans (add_le_add_left (center_cutReduced_le_walk μ t ω happ) (B : EReal))
  simp only [reducedCost_append, ← EReal.coe_add, EReal.coe_le_coe_iff] at h ⊢
  linarith only [h]

end FPPCurvature
