/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A walk across two columns contains a subwalk confined between them. -/

public section

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- Start at the last visit to the left column before the first visit to the right column. -/
theorem scForce_exists_column_subwalk {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    {a b : ℤ} (hx : x.1 ≤ a) (hab : a < b) (hy : b ≤ y.1) :
    ∃ (u v : Vertex 1) (q : (latticeGraph 1).Walk u v), q.IsSubwalk p ∧
      u.1 = a ∧ v.1 = b ∧ ∀ z ∈ q.support, a ≤ z.1 ∧ z.1 ≤ b := by
  let col (i : ℕ) := (p.getVert i).1
  have hc₀ : col 0 = x.1 := by simp [col]
  have hcN : col p.length = y.1 := by simp [col]
  have hstep (i : ℕ) (hi : i < p.length) : |col (i + 1) - col i| ≤ 1 := by
    have h := (latticeGraph_adj_iff _ _).1 (p.adj_getVert_succ hi).symm
    change |col (i + 1) - col i| + _ = 1 at h
    linarith only [h, abs_nonneg (vtxY (p.getVert (i + 1)) - vtxY (p.getVert i))]
  have hhit : ∃ j, b ≤ col j := ⟨p.length, hcN ▸ hy⟩
  let j := Nat.find hhit
  have hj : b ≤ col j := Nat.find_spec hhit
  have hjN : j ≤ p.length := Nat.find_min' hhit (hcN ▸ hy)
  have hj₀ : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he, hc₀] at hj
    omega
  have hjmin (l : ℕ) (hl : l < j) : col l < b := lt_of_not_ge (Nat.find_min hhit hl)
  have hjb : col j = b := by
    have hst := abs_le.mp (hstep (j - 1) (by omega))
    rw [show j - 1 + 1 = j by omega] at hst
    have hp := hjmin (j - 1) (by omega)
    omega
  have hret : ∃ k, col (j - k) ≤ a := ⟨j, by rwa [Nat.sub_self, hc₀]⟩
  let k := Nat.find hret
  let i := j - k
  have hi : col i ≤ a := Nat.find_spec hret
  have hkj : k ≤ j := Nat.find_min' hret (by rwa [Nat.sub_self, hc₀])
  have hij : i < j := by
    by_contra! h
    have he : i = j := by dsimp [i]; omega
    rw [he, hjb] at hi
    omega
  have hafter (l : ℕ) (hil : i < l) (hlj : l ≤ j) : a < col l := by
    have hmin := Nat.find_min hret (m := j - l) (show j - l < k by dsimp [i] at hil; omega)
    rwa [show j - (j - l) = l by omega, not_le] at hmin
  have hia : col i = a := by
    have hst := abs_le.mp (hstep i (by omega))
    have hsucc := hafter (i + 1) (by omega) (by omega)
    omega
  have hcopy : (p.take j).getVert i = p.getVert i := by
    rw [Walk.take_getVert, min_eq_right hij.le]
  let q := ((p.take j).drop i).copy hcopy rfl
  refine ⟨p.getVert i, p.getVert j, q, ?_, hia, hjb, ?_⟩
  · exact (((p.take j).isSubwalk_drop i).trans (p.isSubwalk_take j)).copy hcopy rfl rfl rfl
  · intro z hz
    obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hqLen : q.length = j - i := by simp [q, min_eq_left hjN]
    have hlj : i + l ≤ j := by omega
    have he : (q.getVert l).1 = col (i + l) := by
      simp [q, col, Walk.drop_getVert, Walk.take_getVert, min_eq_right hlj]
    rw [he]
    constructor
    · by_cases heq : i + l = i
      · rw [heq, hia]
      · exact (hafter _ (by omega) hlj).le
    · rcases hlj.eq_or_lt with heq | hlt
      · rw [heq, hjb]
      · exact (hjmin _ hlt).le

end FPPLattice

end
