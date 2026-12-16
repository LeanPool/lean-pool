/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Priced
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Fixed-endpoint slack and the separation of the two encounter prefixes. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_reducedCost_le_cutReduced_add (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (a b : ℤ) (f g : ℤ → EReal) (ω : Config 1) {y w : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) (s : ℝ)
    (hfin : pricedCost μ t L a b f g ω π ≠ ⊤ ∧ pricedCost μ t L a b f g ω π ≠ ⊥)
    (hclose : pricedCost μ t L a b f g ω π ≤ layeredValue μ t L a b f g ω + (s : EReal)) :
    (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤ cutReduced μ t L ω a b y w + (s :
      EReal) := by
  obtain hf | hfx | hf := EReal.rec (motive := fun v => v = ⊥ ∨
    (∃ x : ℝ, v = x) ∨ v = ⊤) (Or.inl rfl) (fun x => Or.inr (Or.inl ⟨x, rfl⟩))
    (Or.inr (Or.inr rfl)) (f y)
  · exact False.elim (hfin.2 (by simp [pricedCost, hf]))
  · obtain ⟨x, hx⟩ := hfx
    obtain hg | hgz | hg := EReal.rec (motive := fun v => v = ⊥ ∨
      (∃ x : ℝ, v = x) ∨ v = ⊤) (Or.inl rfl) (fun x => Or.inr (Or.inl ⟨x, rfl⟩))
      (Or.inr (Or.inr rfl)) (g w)
    · exact False.elim (hfin.2 (by simp [pricedCost, hg]))
    · obtain ⟨z, hz⟩ := hgz
      apply center_priced_le_cutReduced μ t 0 s ω π
      intro q hq
      have hv : layeredValue μ t L a b f g ω ≤ pricedCost μ t L a b f g ω q :=
        iInf_le_of_le y (iInf_le_of_le w (iInf_le_of_le q (iInf_le _ hq)))
      have hh := hclose.trans (add_le_add_left hv (s : EReal))
      simp only [pricedCost, hx, hz, ← EReal.coe_add, EReal.coe_le_coe_iff, reducedCost] at hh
      simp only [zero_mul, sub_zero]
      linarith only [hh]
    · exact False.elim (hfin.1 (by simp [pricedCost, hx, hg, ← EReal.coe_add]))
  · rcases eq_or_ne (g w) ⊥ with hg | hg
    · exact False.elim (hfin.2 (by simp [pricedCost, hg]))
    · exact False.elim (hfin.1 (by simp [pricedCost, hf, EReal.top_add_of_ne_bot hg]))

theorem encounter_prefix_separation {L : ℕ} (hL : 1 ≤ L) {i b : ℤ}
    {x₀ y₀ z₀ x₁ y₁ z₁ : Vertex 1}
    (p₀ : (latticeGraph 1).Walk x₀ y₀) (p₁ : (latticeGraph 1).Walk x₁ y₁)
    (q₀ : (latticeGraph 1).Walk y₀ z₀) (q₁ : (latticeGraph 1).Walk y₁ z₁)
    (hd : Disjoint (walkEdgeSet p₀) (walkEdgeSet p₁))
    (hq₀ : IsLayeredWalk L i b q₀) (hq₁ : IsLayeredWalk L i b q₁) :
    ∀ e ∈ walkEdgeSet (p₀.append q₀), e ∈ walkEdgeSet (p₁.append q₁) →
      i * L ≤ edgeColumn e := by
  intro e h₀ h₁
  rw [approach_walkEdgeSet_append] at h₀ h₁
  have hedge {x y : Vertex 1} {q : (latticeGraph 1).Walk x y}
      (hq : IsLayeredWalk L i b q) (he : e ∈ walkEdgeSet q) : i * L ≤ edgeColumn e := by
    change e.val ∈ q.edges at he
    rw [Walk.edges] at he
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
    have hh : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
    rw [← hh]
    exact (mul_le_mul_of_nonneg_right (hq.1 d hd).2.1 (Int.natCast_nonneg L)).trans
      (approach_dart_column_ge hL d)
  rcases h₀ with h | h
  · rcases h₁ with h' | h'
    · exact False.elim (Set.disjoint_left.mp hd h h')
    · exact hedge hq₁ h'
  · exact hedge hq₀ h

end FPPCurvature
