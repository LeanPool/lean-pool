/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Geodesic confinement and the resulting lower bound for unbounded typical boxes
(J1:718–722, J1:955–963). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open SimpleGraph.Walk

/-- A sub-walk of a geodesic is a geodesic. -/
theorem walkCost_eq_passageTime_of_append (ω : Config 1) {x y u v : Vertex 1}
    (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v y)
    (h : walkCost ω (p.append (q.append r)) = passageTime ω x y) :
    walkCost ω q = passageTime ω u v := by
  refine le_antisymm ?_ (passageTime_le_walkCost ω q)
  have hle : walkCost ω p + (walkCost ω q + walkCost ω r) ≤
      walkCost ω p + (passageTime ω u v + walkCost ω r) := calc
    _ = passageTime ω x y := by simpa only [walkCost_append] using h
    _ ≤ passageTime ω x u + passageTime ω u y := passageTime_triangle ω x u y
    _ ≤ passageTime ω x u + (passageTime ω u v + passageTime ω v y) :=
      add_le_add_right (passageTime_triangle ω u v y) _
    _ ≤ _ := add_le_add (passageTime_le_walkCost ω p)
      (add_le_add_right (passageTime_le_walkCost ω r) _)
  exact le_of_add_le_add_right (le_of_add_le_add_left hle)

/-- J1 Lemma 2.2 (1) (J1:955–962): in a typical box (unbounded case) a geodesic between two
points of `B₂` stays in `B₃`. -/
theorem walkIn_of_isTypicalBoxU {τ δ a Θ : ℝ} {N r₁ r₂ r₃ : ℕ} {s : Vertex 1} {ω : Config 1}
    (hT : IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s ω) (ha : 0 < a) (hN : 1 ≤ N) (hr : r₂ < r₃)
    {x y : Vertex 1} (hx : x ∈ patBox N r₂ s) (hy : y ∈ patBox N r₂ s)
    (σ : (latticeGraph 1).Walk x y) (hσ : walkCost ω σ = passageTime ω x y) :
    WalkIn (patBox N r₃ s) σ := by
  classical
  obtain ⟨α, hα, hαcost⟩ := hT.1 x hx
  obtain ⟨β, _, hβcost⟩ := hT.1 y hy
  have hupper : (walkCost ω σ : ℝ) ≤ 2 * a * N := calc
    _ ≤ (walkCost ω (α.reverse.append β) : ℝ) := by
      rw [hσ]
      exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (α.reverse.append β))
    _ = (walkCost ω α : ℝ) + (walkCost ω β : ℝ) := by
      rw [walkCost_append, walkCost_reverse, NNReal.coe_add]
    _ ≤ 2 * a * N := by linarith only [hαcost, hβcost]
  have hx₃ : x ∈ patBox N r₃ s := le_trans hx (Nat.mul_le_mul_right N hr.le)
  by_contra hout
  have hex : ∃ i, i ≤ σ.length ∧ σ.getVert i ∉ patBox N r₃ s := by
    unfold WalkIn at hout
    push Not at hout
    obtain ⟨w, hw, hwout⟩ := hout
    obtain ⟨i, hi, hlen⟩ := mem_support_iff_exists_getVert.mp hw
    exact ⟨i, hlen, hi ▸ hwout⟩
  let i := Nat.find hex
  have hi : i ≤ σ.length ∧ σ.getVert i ∉ patBox N r₃ s := Nat.find_spec hex
  have hi₀ : 0 < i := by
    by_contra! h
    exact hi.2 (by simpa only [Nat.eq_zero_of_le_zero h, getVert_zero] using hx₃)
  let j := i - 1
  have hji : j + 1 = i := by dsimp [j]; omega
  have hj : j < i := by omega
  have inside (t : ℕ) (ht : t < i) : σ.getVert t ∈ patBox N r₃ s := by
    by_contra htout
    exact Nat.find_min hex ht ⟨ht.le.trans hi.1, htout⟩
  have hjDist : l1Dist (σ.getVert j) (N • s) = r₃ * N := by
    have hjin : l1Dist (σ.getVert j) (N • s) ≤ r₃ * N := inside j hj
    have hiout : ¬ l1Dist (σ.getVert i) (N • s) ≤ r₃ * N := hi.2
    have hadj := σ.adj_getVert_succ (hj.trans_le hi.1)
    have htri := l1Dist_triangle (σ.getVert (j + 1)) (σ.getVert j) (N • s)
    rw [l1Dist_of_adj hadj.symm, hji] at htri
    omega
  have hprefix : WalkIn (patBox N r₃ s) (σ.take j) := by
    intro w hw
    obtain ⟨t, ht, _⟩ := mem_support_iff_exists_getVert.mp hw
    rw [take_getVert] at ht
    rw [← ht]
    exact inside _ ((min_le_left _ _).trans_lt hj)
  have hcombined : WalkIn (patBox N r₃ s) (α.append (σ.take j)) := by
    intro w hw
    rcases (mem_support_append_iff _ _).mp hw with h | h
    · exact hα w h
    · exact hprefix w h
  have hlower := hT.2.1 (σ.getVert j) hjDist (α.append (σ.take j)) hcombined
  rw [walkCost_append, NNReal.coe_add] at hlower
  have hprefixCost : walkCost ω (σ.take j) ≤ walkCost ω σ := calc
    _ ≤ walkCost ω (σ.take j) + walkCost ω (σ.drop j) := le_self_add
    _ = _ := by rw [← walkCost_append, append_take_drop_eq]
  have hcost : (walkCost ω (σ.take j) : ℝ) ≤ 2 * a * N :=
    (NNReal.coe_le_coe.mpr hprefixCost).trans hupper
  have hpos : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr (by omega))
  linarith only [hlower, hαcost, hcost, hpos]

/-- Typical item (iii) (unbounded case) for geodesics between points of `B₂`. -/
theorem le_walkCost_of_isTypicalBoxU {τ δ a Θ : ℝ} {N r₁ r₂ r₃ : ℕ} {s : Vertex 1}
    {ω : Config 1} (hT : IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s ω) (ha : 0 < a) (hN : 1 ≤ N)
    (hr : r₂ < r₃) {x y : Vertex 1} (hx : x ∈ patBox N r₂ s) (hy : y ∈ patBox N r₂ s)
    (hxy : (r₂ - r₁) * N ≤ l1Dist x y)
    (σ : (latticeGraph 1).Walk x y) (hσ : walkCost ω σ = passageTime ω x y) :
    (τ + δ) * (l1Dist x y : ℝ) ≤ walkCost ω σ := by
  have hwalk := walkIn_of_isTypicalBoxU hT ha hN hr hx hy σ hσ
  exact hT.2.2.1 x (hwalk x σ.start_mem_support) y (hwalk y σ.end_mem_support) hxy σ hwalk

end FPPCurvature
