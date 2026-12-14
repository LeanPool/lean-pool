/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! The exact cost exchange at a shared edge in aligned coordinates (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem splice_walkCost_congr_darts {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {ω ω' : Config 1}
    (h : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    walkCost ω p = walkCost ω' p := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem splice_dart_weight_of_layer {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {ω ω' : Config 1}
    (h : ∀ x : Edge 1, x ∈ walkEdgeSet p → a ≤ layerOf L x → layerOf L x < b → ω x = ω' x)
    (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) :
    ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩ := by
  apply h _ _ (hp.1 _ hd).2.1 (hp.1 _ hd).2.2
  change d.edge ∈ p.edges
  rw [Walk.edges_eq_map_darts]
  exact List.mem_map_of_mem hd

private theorem splice_edge_of_append_left {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (x : Edge 1) (hx : x ∈ walkEdgeSet p) : x ∈ walkEdgeSet (p.append q) := by
  change x.val ∈ (p.append q).edges
  rw [Walk.edges_append]
  exact List.mem_append.mpr (Or.inl hx)

private theorem splice_edge_of_append_right {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (x : Edge 1) (hx : x ∈ walkEdgeSet q) : x ∈ walkEdgeSet (p.append q) := by
  change x.val ∈ (p.append q).edges
  rw [Walk.edges_append]
  exact List.mem_append.mpr (Or.inr hx)

/-- Exchange the suffixes of two prefixes. The two primary costs and the two secondary costs
have the same respective sums, provided the fields coincide from the shared layer to the cuts. -/
theorem splice_cross_prefix_costs (μ : PtNorm 1) (t : ℝ) {L : ℕ} {a b c d : ℤ}
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk u' v')
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L c d q)
    {x : Edge 1} (hxp : x ∈ walkEdgeSet p) (hxq : x ∈ walkEdgeSet q)
    (ω ω' σ σ' : Config 1)
    (he : ∀ y : Edge 1, (y ∈ walkEdgeSet p ∧ layerOf L y < b ∨
      y ∈ walkEdgeSet q ∧ layerOf L y < d) → layerOf L x ≤ layerOf L y →
        ω y = ω' y ∧ σ y = σ' y) :
    ∃ (P : (latticeGraph 1).Walk u v') (Q : (latticeGraph 1).Walk u' v),
      IsLayeredWalk L a d P ∧ IsLayeredWalk L c b Q ∧
      kernelCost μ t ω P + kernelCost μ t ω' Q =
        kernelCost μ t ω p + kernelCost μ t ω' q ∧
      walkCost σ P + walkCost σ' Q = walkCost σ p + walkCost σ' q := by
  obtain ⟨_, p₁, p₂, q₁, q₂, _, hp', hq', _, hp₂, _, hq₂, hP, hQ⟩ :=
    splice_layered_walks_at_edge p q hp hq hxp hxq
  have hep (y : Edge 1) (hy : y ∈ walkEdgeSet p₂) (hlo : layerOf L x ≤ layerOf L y)
      (hhi : layerOf L y < b) :=
    he y (Or.inl ⟨hp' ▸ splice_edge_of_append_right p₁ p₂ y hy, hhi⟩) hlo
  have heq (y : Edge 1) (hy : y ∈ walkEdgeSet q₂) (hlo : layerOf L x ≤ layerOf L y)
      (hhi : layerOf L y < d) :=
    he y (Or.inr ⟨hq' ▸ splice_edge_of_append_right q₁ q₂ y hy, hhi⟩) hlo
  have hkp := upper_kernelCost_congr (μ := μ) (t := t) p₂ (splice_dart_weight_of_layer p₂ hp₂
    (fun y hy hl hh => (hep y hy hl hh).1))
  have hkq := upper_kernelCost_congr (μ := μ) (t := t) q₂ (splice_dart_weight_of_layer q₂ hq₂
    (fun y hy hl hh => (heq y hy hl hh).1))
  have hsp := splice_walkCost_congr_darts p₂ (splice_dart_weight_of_layer p₂ hp₂
    (fun y hy hl hh => (hep y hy hl hh).2))
  have hsq := splice_walkCost_congr_darts q₂ (splice_dart_weight_of_layer q₂ hq₂
    (fun y hy hl hh => (heq y hy hl hh).2))
  refine ⟨p₁.append q₂, q₁.append p₂, hP, hQ, ?_, ?_⟩
  · rw [← hp', ← hq']
    simp only [options_kernelCost_append, hkp, hkq]
    ring
  · rw [← hp', ← hq']
    simp only [walkCost_append, hsp, hsq]
    ac_rfl

/-- Exchange the prefixes of two suffixes. The price at each terminal vertex stays with the
field of its retained suffix. -/
theorem splice_cross_suffix_costs (μ : PtNorm 1) (t : ℝ) {L : ℕ} {a b c d : ℤ}
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk u' v')
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L c d q)
    {x : Edge 1} (hxp : x ∈ walkEdgeSet p) (hxq : x ∈ walkEdgeSet q)
    (ω ω' σ σ' : Config 1)
    (he : ∀ y : Edge 1, (y ∈ walkEdgeSet p ∧ a ≤ layerOf L y ∨
      y ∈ walkEdgeSet q ∧ c ≤ layerOf L y) → layerOf L y ≤ layerOf L x →
        ω y = ω' y ∧ σ y = σ' y) :
    ∃ (P : (latticeGraph 1).Walk u' v) (Q : (latticeGraph 1).Walk u v'),
      IsLayeredWalk L c b P ∧ IsLayeredWalk L a d Q ∧
      kernelCost μ t ω P + kernelCost μ t ω' Q =
        kernelCost μ t ω p + kernelCost μ t ω' q ∧
      walkCost σ P + walkCost σ' Q = walkCost σ p + walkCost σ' q := by
  obtain ⟨_, p₁, p₂, q₁, q₂, _, hp', hq', hp₁, _, hq₁, _, hQ, hP⟩ :=
    splice_layered_walks_at_edge p q hp hq hxp hxq
  have hep (y : Edge 1) (hy : y ∈ walkEdgeSet p₁) (hlo : a ≤ layerOf L y)
      (hhi : layerOf L y < layerOf L x + 1) :=
    he y (Or.inl ⟨hp' ▸ splice_edge_of_append_left p₁ p₂ y hy, hlo⟩) (by omega)
  have heq (y : Edge 1) (hy : y ∈ walkEdgeSet q₁) (hlo : c ≤ layerOf L y)
      (hhi : layerOf L y < layerOf L x + 1) :=
    he y (Or.inr ⟨hq' ▸ splice_edge_of_append_left q₁ q₂ y hy, hlo⟩) (by omega)
  have hkp := upper_kernelCost_congr (μ := μ) (t := t) p₁ (splice_dart_weight_of_layer p₁ hp₁
    (fun y hy hl hh => (hep y hy hl hh).1))
  have hkq := upper_kernelCost_congr (μ := μ) (t := t) q₁ (splice_dart_weight_of_layer q₁ hq₁
    (fun y hy hl hh => (heq y hy hl hh).1))
  have hsp := splice_walkCost_congr_darts p₁ (splice_dart_weight_of_layer p₁ hp₁
    (fun y hy hl hh => (hep y hy hl hh).2))
  have hsq := splice_walkCost_congr_darts q₁ (splice_dart_weight_of_layer q₁ hq₁
    (fun y hy hl hh => (heq y hy hl hh).2))
  refine ⟨q₁.append p₂, p₁.append q₂, hP, hQ, ?_, ?_⟩
  · rw [← hp', ← hq']
    simp only [options_kernelCost_append, hkp, hkq]
    ring
  · rw [← hp', ← hq']
    simp only [walkCost_append, hsp, hsq]
    ac_rfl

end FPPCurvature
