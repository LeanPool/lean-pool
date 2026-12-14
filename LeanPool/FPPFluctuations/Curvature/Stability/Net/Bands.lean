/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Geometry
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Bands
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Tactic.Linarith

/-! The two crossing pieces surrounding a specified visit (pl:2912). -/

public section

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal

namespace FPPCurvature

/-- Strip membership splits over concatenation. -/
theorem visitNet_isStripWalk_append_iff {a b : ℤ} {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z) :
    IsStripWalk a b (p.append q) ↔ IsStripWalk a b p ∧ IsStripWalk a b q := by
  simp only [IsStripWalk, Walk.darts_append, List.mem_append, or_imp, forall_and]

/-- Each visited vertex is in the strip when the starting vertex is in the strip. -/
theorem visitNet_columns_of_mem_support {a b : ℤ} {x y z : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk a b p)
    (hx : a ≤ x.1 ∧ x.1 ≤ b) (hz : z ∈ p.support) : a ≤ z.1 ∧ z.1 ≤ b := by
  rw [← Walk.cons_map_snd_darts, List.mem_cons, List.mem_map] at hz
  rcases hz with rfl | ⟨d, hd, rfl⟩
  · exact hx
  · exact (hp d hd).1 _ (Sym2.mem_mk_right _ _)

/-- Substitution in a concatenation transfers the full walk's slack to the middle piece. -/
theorem visitNet_subwalk_le {a b : ℤ} {ω : Config 1} {L : ℝ} {x u v y : Vertex 1}
    {p : (latticeGraph 1).Walk x u} {q : (latticeGraph 1).Walk u v}
    {r : (latticeGraph 1).Walk v y} (hp : IsStripWalk a b p) (hr : IsStripWalk a b r)
    (hmin : ∀ s : (latticeGraph 1).Walk x y, IsStripWalk a b s →
      (walkCost ω (p.append (q.append r)) : ℝ) ≤ walkCost ω s + L)
    (s : (latticeGraph 1).Walk u v) (hs : IsStripWalk a b s) :
    (walkCost ω q : ℝ) ≤ walkCost ω s + L := by
  have h := hmin (p.append (s.append r)) ((visitNet_isStripWalk_append_iff p _).mpr
    ⟨hp, (visitNet_isStripWalk_append_iff s r).mpr ⟨hs, hr⟩⟩)
  simp only [Infra.FPP.walkCost_append, NNReal.coe_add] at h
  linarith only [h]

/-- The portion before a particular visit supplies the early crossing, and the portion after
it supplies the late crossing. Both pieces meet each band face only at their endpoints. -/
theorem visitNet_crossings_around_visit {x m y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (hm : m ∈ π.support) {b c : ℤ} {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (hx : x.1 ≤ b) (hbm : b + (s : ℤ) ≤ m.1) (hmc : m.1 ≤ c) (hy : c + (k : ℤ) ≤ y.1) :
    ∃ (u v w z : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
      (r : (latticeGraph 1).Walk v m) (p' : (latticeGraph 1).Walk m w)
      (q' : (latticeGraph 1).Walk w z) (r' : (latticeGraph 1).Walk z y),
      π = p.append (q.append (r.append (p'.append (q'.append r')))) ∧
      u.1 = b ∧ v.1 = b + s ∧ w.1 = c ∧ z.1 = c + k ∧
      (∀ j ∈ q.support, (b < j.1 ∧ j.1 < b + s) ∨ j = u ∨ j = v) ∧
      (∀ j ∈ q'.support, (c < j.1 ∧ j.1 < c + k) ∨ j = w ∨ j = z) := by
  classical
  obtain ⟨f, g, hfg⟩ := (Walk.mem_support_iff_exists_append).mp hm
  obtain ⟨u, v, p, q, r, hf, hu, hv, hq⟩ := separate_crossing_piece f hs hx hbm
  obtain ⟨w, z, p', q', r', hg, hw, hz, hq'⟩ := separate_crossing_piece g hk hmc hy
  exact ⟨u, v, w, z, p, q, r, p', q', r', by
    rw [hfg, hf, hg]
    simp only [Walk.append_assoc], hu, hv, hw, hz, hq, hq'⟩

/-- Loop erasure inside a crossing preserves the two faces, keeps only visited vertices,
and cannot increase reduced cost. -/
theorem visitNet_bypass_crossing (μ : PtNorm 1) (t p : ℝ) (ω : Config 1)
    {x y : Vertex 1} (q : (latticeGraph 1).Walk x y) {b : ℤ} {s : ℕ} (hs : 0 < s)
    (hx : x.1 = b) (hy : y.1 = b + s)
    (hq : ∀ z ∈ q.support, (b < z.1 ∧ z.1 < b + s) ∨ z = x ∨ z = y) :
    ∃ q' : (latticeGraph 1).Walk x y, q'.IsPath ∧ IsStripWalk b (b + s) q' ∧
      (∀ z ∈ q'.support, z ∈ q.support) ∧ reducedCost μ t p ω q' ≤ reducedCost μ t p ω q := by
  classical
  have hsub := q.support_bypass_subset_support
  refine ⟨q.bypass, q.bypass_isPath, compare_bandCrossing_isStripWalk hs
    ⟨q.bypass_isPath, hx, hy, fun z hz => hq z (hsub hz)⟩, fun _ hz => hsub hz, ?_⟩
  exact sub_le_sub_right (NNReal.coe_le_coe.mpr (Infra.FPP.walkCost_bypass_le ω q)) _

end FPPCurvature
