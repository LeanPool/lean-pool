/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The long-walk estimate of J1:1251–1253, applied up to the first exit from the outer box. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP
open SimpleGraph.Walk

/-- Typical item (ii) for walks that may leave `B₄`: a walk from `B₂` to a point at distance at
least `k` (`N ≤ k ≤ (r₄ - r₂) N`) costs at least `(τ + δ) k`. -/
theorem le_walkCost_of_isTypicalBox {μ : PtNorm 1} {τ δ ε : ℝ} {N r₂ r₃ r₄ : ℕ}
    {s : Vertex 1} {ω : Config 1} (hT : IsTypicalBox μ τ δ ε N r₃ r₄ s ω) (hτδ : 0 ≤ τ + δ)
    (hr : r₂ ≤ r₄) {a b : Vertex 1} (ha : a ∈ patBox N r₂ s) (σ : (latticeGraph 1).Walk a b)
    (k : ℕ) (hNk : N ≤ k) (hkab : k ≤ l1Dist a b) (hk : k ≤ (r₄ - r₂) * N) :
    (τ + δ) * (k : ℝ) ≤ walkCost ω σ := by
  classical
  have ha₄ : a ∈ patBox N r₄ s := le_trans ha (Nat.mul_le_mul_right N hr)
  have lower {y : Vertex 1} (hy : y ∈ patBox N r₄ s) (hyDist : k ≤ l1Dist a y)
      (p : (latticeGraph 1).Walk a y) (hp : WalkIn (patBox N r₄ s) p) :
      (τ + δ) * (k : ℝ) ≤ walkCost ω p :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hyDist) hτδ).trans
      (hT.1 a ha₄ y hy (hNk.trans hyDist) p hp)
  by_cases hσ : WalkIn (patBox N r₄ s) σ
  · exact lower (hσ b σ.end_mem_support) hkab σ hσ
  · have hex : ∃ i, i ≤ σ.length ∧ σ.getVert i ∉ patBox N r₄ s := by
      unfold WalkIn at hσ
      push Not at hσ
      obtain ⟨w, hw, hwout⟩ := hσ
      obtain ⟨i, hi, hlen⟩ := mem_support_iff_exists_getVert.mp hw
      exact ⟨i, hlen, hi ▸ hwout⟩
    let i := Nat.find hex
    have hi : i ≤ σ.length ∧ σ.getVert i ∉ patBox N r₄ s := Nat.find_spec hex
    have hi₀ : 0 < i := by
      by_contra! h
      exact hi.2 (by simpa only [Nat.eq_zero_of_le_zero h, getVert_zero] using ha₄)
    let j := i - 1
    have hji : j + 1 = i := by dsimp [j]; omega
    have hj : j < i := by omega
    have inside (t : ℕ) (ht : t < i) : σ.getVert t ∈ patBox N r₄ s := by
      by_contra hout
      exact Nat.find_min hex ht ⟨ht.le.trans hi.1, hout⟩
    have hy := inside j hj
    have hadj := σ.adj_getVert_succ (hj.trans_le hi.1)
    have htri := l1Dist_triangle (σ.getVert (j + 1)) (σ.getVert j) (N • s)
    rw [l1Dist_of_adj hadj.symm, hji] at htri
    have hyDist : l1Dist (σ.getVert j) (N • s) = r₄ * N := by
      change l1Dist (σ.getVert j) (N • s) ≤ r₄ * N at hy
      have hout : ¬ l1Dist (σ.getVert i) (N • s) ≤ r₄ * N := hi.2
      omega
    have hdist : k ≤ l1Dist a (σ.getVert j) := by
      have h := l1Dist_triangle (σ.getVert j) a (N • s)
      rw [hyDist, l1Dist_comm (σ.getVert j) a] at h
      have haDist : l1Dist a (N • s) ≤ r₂ * N := ha
      rw [Nat.sub_mul] at hk
      omega
    have hwalk : WalkIn (patBox N r₄ s) (σ.take j) := by
      intro w hw
      obtain ⟨t, ht, _⟩ := mem_support_iff_exists_getVert.mp hw
      rw [take_getVert] at ht
      rw [← ht]
      exact inside _ ((min_le_left _ _).trans_lt hj)
    refine (lower hy hdist (σ.take j) hwalk).trans ?_
    have hcost : walkCost ω (σ.take j) ≤ walkCost ω σ := calc
      _ ≤ walkCost ω (σ.take j) + walkCost ω (σ.drop j) := le_self_add
      _ = _ := by rw [← walkCost_append, append_take_drop_eq]
    exact NNReal.coe_le_coe.mpr hcost

end FPPCurvature
