/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Every nearest-neighbor walk between the two faces contains a strip crossing. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The longitudinal component of a planar point has size at most its Euclidean norm. -/
theorem stripCompare_abs_fst_le_norm (v : Pt 1) : |v.fst| ≤ ‖v‖ :=
  WithLp.norm_fst_le _ v

/-- The transverse component of a planar point has size at most its Euclidean norm. -/
theorem stripCompare_abs_snd_le_norm (v : Pt 1) : |v.snd 0| ≤ ‖v‖ :=
  (PiLp.norm_apply_le v.snd 0).trans (WithLp.norm_snd_le _ v)

/-- A subwalk crosses the strip from its last left-face vertex before the first right-face
vertex. The subwalk has no vertical edge on either face. -/
theorem exists_stripCrossing_walkCost_le {ω : Config 1} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hxy : x.1 < y.1) :
    ∃ u ∈ p.support, ∃ v ∈ p.support, u.1 = x.1 ∧ v.1 = y.1 ∧
      ∃ q : (latticeGraph 1).Walk u v, IsStripWalk x.1 y.1 q ∧ walkCost ω q ≤ walkCost ω p := by
  classical
  let a := x.1
  let b := y.1
  let col (i : ℕ) := (p.getVert i).1
  have hc₀ : col 0 = a := by simp [col, a]
  have hcN : col p.length = b := by simp [col, b]
  have hstep (i : ℕ) (hi : i < p.length) : |col (i + 1) - col i| ≤ 1 := by
    have h := stripCompare_abs_fst_le_norm (point (p.getVert (i + 1)) - point (p.getVert i))
    have hnorm := norm_point_sub_point_of_adj (p.adj_getVert_succ hi)
    rw [norm_sub_rev] at hnorm
    rw [hnorm] at h
    change |((col (i + 1) : ℤ) : ℝ) - ((col i : ℤ) : ℝ)| ≤ 1 at h
    exact_mod_cast h
  have hhit : ∃ j, b ≤ col j := ⟨p.length, hcN.ge⟩
  let j := Nat.find hhit
  have hj : b ≤ col j := Nat.find_spec hhit
  have hjN : j ≤ p.length := Nat.find_min' hhit hcN.ge
  have hj₀ : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he, hc₀] at hj
    exact (not_le_of_gt hxy) hj
  have hjmin (k : ℕ) (hk : k < j) : col k < b := lt_of_not_ge (Nat.find_min hhit hk)
  have hjb : col j = b := by
    have hst := abs_le.mp (hstep (j - 1) (by omega))
    rw [show j - 1 + 1 = j by omega] at hst
    have hp := hjmin (j - 1) (by omega)
    omega
  have hret : ∃ k, col (j - k) ≤ a := ⟨j, by rw [Nat.sub_self, hc₀]⟩
  let k := Nat.find hret
  let i := j - k
  have hi : col i ≤ a := Nat.find_spec hret
  have hkj : k ≤ j := Nat.find_min' hret (by rw [Nat.sub_self, hc₀])
  have hij : i < j := by
    by_contra! h
    have he : i = j := by dsimp [i]; omega
    rw [he, hjb] at hi
    exact (not_le_of_gt hxy) hi
  have hafter (l : ℕ) (hil : i < l) (hlj : l ≤ j) : a < col l := by
    have hmin := Nat.find_min hret (m := j - l) (show j - l < k by dsimp [i] at hil; omega)
    rwa [show j - (j - l) = l by omega, not_le] at hmin
  have hia : col i = a := by
    have hst := abs_le.mp (hstep i (by omega))
    have hsucc := hafter (i + 1) (by omega) (by omega)
    omega
  let q := ((p.take j).drop i).copy (by rw [Walk.take_getVert, min_eq_right hij.le]) rfl
  refine ⟨p.getVert i, p.getVert_mem_support i, p.getVert j, p.getVert_mem_support j, hia, hjb,
    q, ?_, ?_⟩
  · have hqLen : q.length = j - i := by
      simp [q, min_eq_left hjN]
    have hqVert (l : ℕ) (hl : l ≤ q.length) : q.getVert l = p.getVert (i + l) := by
      rw [hqLen] at hl
      simp [q, Walk.drop_getVert, Walk.take_getVert, min_eq_right (by omega : i + l ≤ j)]
    intro d hd
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hd
    have hl' : l < q.length := by simpa only [Walk.length_darts] using hl
    have hleft := hqVert l hl'.le
    have hright := hqVert (l + 1) (by omega)
    have hindices : i + l < j ∧ i + (l + 1) ≤ j := by omega
    have hlo (m : ℕ) (hm : i ≤ m) (hm' : m ≤ j) : a ≤ col m := by
      rcases hm.eq_or_lt with rfl | hm
      · exact hia.ge
      · exact (hafter m hm hm').le
    have hhi (m : ℕ) (hm : m ≤ j) : col m ≤ b := by
      rcases hm.eq_or_lt with rfl | hm
      · exact hjb.le
      · exact (hjmin m hm).le
    rw [Walk.darts_getElem_eq_getVert]
    change (∀ z ∈ s(q.getVert l, q.getVert (l + 1)), a ≤ z.1 ∧ z.1 ≤ b) ∧
      ¬ ∃ c ∈ ({a, b} : Set ℤ), ∀ z ∈ s(q.getVert l, q.getVert (l + 1)), z.1 = c
    rw [hleft, hright]
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hlo _ (by omega) hindices.1.le, hhi _ hindices.1.le⟩
      · exact ⟨hlo _ (by omega) hindices.2, hhi _ hindices.2⟩
    · rintro ⟨c, hc, heq⟩
      have hlc : col (i + l) = c := heq _ (Sym2.mem_mk_left _ _)
      have hrc : col (i + (l + 1)) = c := heq _ (Sym2.mem_mk_right _ _)
      rcases Set.mem_insert_iff.mp hc with hc | hc
      · exact (hafter _ (by omega) hindices.2).ne' (hrc.trans hc)
      · exact (hjmin _ hindices.1).ne (hlc.trans (Set.mem_singleton_iff.mp hc))
  · have hcost {s t s' t' : Vertex 1} (r : (latticeGraph 1).Walk s t)
        (hs : s = s') (ht : t = t') : walkCost ω (r.copy hs ht) = walkCost ω r := by
      subst_vars
      rw [Walk.copy_rfl_rfl]
    dsimp [q]
    rw [hcost]
    calc
      _ ≤ walkCost ω (((p.take j).take i).append ((p.take j).drop i)) := by
        rw [walkCost_append]
        exact le_add_of_nonneg_left (zero_le)
      _ = walkCost ω (p.take j) := by rw [Walk.append_take_drop_eq]
      _ ≤ walkCost ω p := by
        have h := congrArg (walkCost ω) (p.append_take_drop_eq j)
        rw [walkCost_append] at h
        rw [← h]
        exact le_add_of_nonneg_right (zero_le)

end FPPLattice

end
