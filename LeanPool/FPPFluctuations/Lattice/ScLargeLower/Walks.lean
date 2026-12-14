/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScLargeCut
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Indexed segments of a self-avoiding walk and their edge certificates. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Geodesics SimpleGraph
open scoped NNReal BigOperators

theorem scLargeLower_step_bound {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    {i : ℕ} (hi : i < γ.length) {n t w δ : ℝ} (hn : 0 < n) (hw : 0 < w)
    (ht : |t| ≤ 2) (hnδ : 1 ≤ n * (δ / 10)) (hwδ : 2 ≤ w * (δ / 10)) :
    let z := γ.getVert (i + 1) - γ.getVert i
    max |scCoordR n z| |scCoordY t w z| ≤ δ / 10 := by
  have hn' : n⁻¹ ≤ δ / 10 := by rw [← one_div, div_le_iff₀ hn, mul_comm]; exact hnδ
  have hw' : 2 / w ≤ δ / 10 := (div_le_iff₀ hw).2 (by simpa only [mul_comm] using hwδ)
  have hδ : 0 ≤ δ / 10 := (inv_nonneg.mpr hn.le).trans hn'
  have htw : |t| / w ≤ δ / 10 := (div_le_div_of_nonneg_right ht hw.le).trans hw'
  have hww : w⁻¹ ≤ δ / 10 := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (by norm_num) hw.le).trans hw'
  have ha := latticeGraph_adj_iff_sub.mp (γ.adj_getVert_succ hi)
  dsimp only
  apply max_le
  · rcases ha with h | h | ⟨j, h | h⟩ <;> rw [h] <;>
      first
      | simpa [scCoordR, abs_div, abs_of_pos hn] using hn'
      | simpa [scCoordR, abs_div, abs_of_pos hn] using hδ
  · rcases ha with h | h | ⟨j, h | h⟩ <;> rw [h] <;>
      first
      | simpa [scCoordY, abs_div, abs_of_pos hw] using htw
      | simpa [scCoordY, abs_div, abs_of_pos hw, Subsingleton.elim j (0 : Fin 1)] using hww

/-- The subwalk from index `i` to index `j`. -/
@[expose] def scLargeLowerSegment {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    (latticeGraph 1).Walk (γ.getVert i) (γ.getVert j) :=
  ((γ.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij])

theorem scLargeLower_segment_isPath {u v : Vertex 1} {γ : (latticeGraph 1).Walk u v}
    (hγ : γ.IsPath) {i j : ℕ} (hij : i ≤ j) : (scLargeLowerSegment γ hij).IsPath := by
  simpa [scLargeLowerSegment] using (hγ.drop i).take (j - i)

private theorem scLargeLower_edges_segment {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    (scLargeLowerSegment γ hij).edges = (γ.edges.drop i).take (j - i) := by
  simp [scLargeLowerSegment, Walk.edges_take, Walk.edges_drop]

theorem scLargeLower_segment_disjoint {u v : Vertex 1} {γ : (latticeGraph 1).Walk u v}
    (hγ : γ.IsPath) {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    Disjoint (walkEdgeFinset (scLargeLowerSegment γ hij))
      (walkEdgeFinset (scLargeLowerSegment γ hkl)) := by
  classical
  have hd : List.Disjoint (γ.edges.take j) (γ.edges.drop j) := by
    have hh := hγ.isTrail.edges_nodup
    rw [← List.take_append_drop j γ.edges] at hh
    exact fun e he hf => (List.nodup_append.mp hh).2.2 e he e hf rfl
  refine Finset.disjoint_left.mpr fun e he hf => hd (a := e.val) ?_ ?_
  · have hm : e.val ∈ (scLargeLowerSegment γ hij).edges := by
      simpa only [walkEdgeFinset, List.mem_toFinset, List.mem_map, Walk.edges, Subtype.ext_iff]
        using he
    rw [scLargeLower_edges_segment] at hm
    rw [List.take_drop, Nat.add_sub_of_le hij] at hm
    exact List.mem_of_mem_drop hm
  · have hm : e.val ∈ (scLargeLowerSegment γ hkl).edges := by
      simpa only [walkEdgeFinset, List.mem_toFinset, List.mem_map, Walk.edges, Subtype.ext_iff]
        using hf
    rw [scLargeLower_edges_segment] at hm
    have hm' := List.mem_of_mem_take hm
    rw [show k = j + (k - j) by omega, ← List.drop_drop] at hm'
    exact List.mem_of_mem_drop hm'

private theorem scLargeLower_cost_segment {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (ω : Config 1) {i j : ℕ} (hij : i ≤ j) :
    (walkCost ω (scLargeLowerSegment γ hij) : ℝ) =
      (walkCost ω (γ.drop i) : ℝ) - walkCost ω (γ.drop j) := by
  have hc := congrArg (walkCost ω) ((γ.drop i).append_take_drop_eq (j - i))
  simp only [walkCost_append] at hc
  have hd : walkCost ω ((γ.drop i).drop (j - i)) = walkCost ω (γ.drop j) := by
    rw [Walk.drop_drop, walkCost_copy, Nat.add_sub_of_le hij]
  rw [hd] at hc
  have hc' := congrArg ((↑) : ℝ≥0 → ℝ) hc
  simp only [NNReal.coe_add] at hc'
  rw [scLargeLowerSegment, walkCost_copy]
  linarith only [hc']

theorem scLargeLower_sum_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    change ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) =
      f (Fin.last m).castSucc - f (Fin.castSucc 0) at h
    simp_rw [Fin.castSucc_succ] at h
    rw [h, Fin.castSucc_zero, Fin.succ_last]
    ring

theorem scLargeLower_cost_segments {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (ω : Config 1) {m : ℕ} (cut : Fin (m + 1) → ℕ) (hzero : cut 0 = 0)
    (hmono : Monotone cut) :
    (∑ i : Fin m, (walkCost ω (scLargeLowerSegment γ (hmono i.castSucc_le_succ)) : ℝ)) +
        (walkCost ω (γ.drop (cut (Fin.last m))) : ℝ) = walkCost ω γ := by
  simp_rw [scLargeLower_cost_segment]
  have h := scLargeLower_sum_sub (fun i => -(walkCost ω (γ.drop (cut i)) : ℝ))
  simp only [neg_sub_neg] at h
  rw [hzero, Walk.drop_zero, walkCost_copy] at h
  linarith only [h]

end FPPLattice
