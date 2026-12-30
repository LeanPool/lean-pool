/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Midpoint bounds needed to identify the original weights of a connector. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An eligible layer edge has midpoint strictly between the two faces, since the vertical edges
on the faces are absent. -/
theorem upper_layer_midpoint_strict {L : ℕ} (hL : 1 ≤ L) (i : ℤ)
    (x : Edge 1) (hx : InLayer L i x) :
    ((i * L : ℤ) : ℝ) < (edgeMidpoint x).1 ∧ (edgeMidpoint x).1 < (((i + 1) * L : ℤ) : ℝ) := by
  obtain ⟨x, hxEdge⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    have hadj : (latticeGraph 1).Adj u v := hxEdge
    have hc : u.1 ≤ min u.1 v.1 + 1 ∧ v.1 ≤ min u.1 v.1 + 1 := by
      rcases CurvatureVariance.Infra.FPP.latticeGraph_adj.mp hadj with rfl | rfl | ⟨_, rfl | rfl⟩
      <;>
        simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero] <;> omega
    have hpos : (0 : ℤ) < L := by omega
    have hdiv : min u.1 v.1 / (L : ℤ) = i := hx.2
    rw [Int.ediv_eq_iff_of_pos hpos] at hdiv
    have hu : i * (L : ℤ) ≤ u.1 ∧ u.1 ≤ (i + 1) * L := by
      rw [add_mul, one_mul]
      omega
    have hv : i * (L : ℤ) ≤ v.1 ∧ v.1 ≤ (i + 1) * L := by
      rw [add_mul, one_mul]
      omega
    change _ < ((↑(u.1 + v.1 : ℤ) : ℝ) / 2) ∧ ((↑(u.1 + v.1 : ℤ) : ℝ) / 2) < _
    rw [Int.cast_add]
    have hne (j : ℤ) : ¬ (u.1 = j * L ∧ v.1 = j * L) := by
      rintro ⟨h₁, h₂⟩
      apply hx.1
      change u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1
      rw [h₁, h₂, min_self]
      exact ⟨rfl, dvd_mul_left _ _⟩
    have hlo : (i * L : ℤ) + (i * L : ℤ) < u.1 + v.1 := by
      have hh := hne i
      omega
    have hhi : u.1 + v.1 < ((i + 1) * L : ℤ) + ((i + 1) * L : ℤ) := by
      have hh := hne (i + 1)
      omega
    constructor
    · exact (lt_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : (i * L : ℤ) * 2 < u.1 +
    v.1))
    · exact (div_lt_iff₀ (by norm_num)).2 (by exact_mod_cast
        (by omega : u.1 + v.1 < ((i + 1) * L : ℤ) * 2))

/-- The midpoint of a shifted edge is the shifted midpoint. -/
theorem upper_shift_midpoint (a : Vertex 1) (x : Edge 1) :
    edgeMidpoint (edgeShift a x) = ((edgeMidpoint x).1 + (a.1 : ℝ), (edgeMidpoint x).2 + (a.2 0 :
    ℝ)) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    apply Prod.ext
    · change ((↑(u.1 + a.1 + (v.1 + a.1) : ℤ) : ℝ) / 2) = (↑(u.1 + v.1 : ℤ) : ℝ) / 2 + a.1
      push_cast
      ring
    · change ((↑(u.2 0 + a.2 0 + (v.2 0 + a.2 0) : ℤ) : ℝ) / 2) =
        (↑(u.2 0 + v.2 0 : ℤ) : ℝ) / 2 + a.2 0
      push_cast
      ring

/-- The two endpoints' transverse bounds imply the same bound at the edge midpoint. -/
theorem upper_midpoint_height_bound (t : ℝ) (o : Vertex 1) (x : Edge 1) {M : ℝ}
    (h : ∀ v ∈ (x : Sym2 (Vertex 1)), |lineOffset t 0 (v - o)| ≤ M) :
    |relHeight t o (edgeMidpoint x)| ≤ M := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    have hu := h u (Sym2.mem_mk_left _ _)
    have hv := h v (Sym2.mem_mk_right _ _)
    have he : relHeight t o (edgeMidpoint ⟨s(u, v), hx⟩) =
        (lineOffset t 0 (u - o) + lineOffset t 0 (v - o)) / 2 := by
      change (((u.2 0 + v.2 0 : ℤ) : ℝ) / 2 - o.2 0) -
        t * (((u.1 + v.1 : ℤ) : ℝ) / 2 - o.1) =
        ((↑(u.2 0 - o.2 0 : ℤ) - 0 - t * ↑(u.1 - o.1 : ℤ)) +
          (↑(v.2 0 - o.2 0 : ℤ) - 0 - t * ↑(v.1 - o.1 : ℤ))) / 2
      push_cast
      ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ (by norm_num)).2
      ((abs_add_le ..).trans (by linarith only [hu, hv]))

/-- The box of a site in either sample is exactly the corresponding slice of the pair region. -/
theorem upper_pairRegion_scaledBox_iff (L d : ℕ) (o ō : Site) (t r W h D : ℝ)
    (e : Bool) (x : RCoord) :
    (e, x) ∈ pairRegion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) ↔
      x ∈ scaledBox t r W h D (siteVertex L d (pairSite o ō e)) := by
  cases e with
  | false => simp [pairRegion, pairSite]
  | true =>
    obtain ⟨c, rfl⟩ := (coordShift (siteShift L d o ō)).surjective x
    have htime : (edgeMidpoint (edgeShift (siteShift L d o ō) c.2)).1 -
        ((siteVertex L d ō).1 : ℝ) = (edgeMidpoint c.2).1 - ((siteVertex L d o).1 : ℝ) := by
      rw [upper_shift_midpoint]
      simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    have hheight : relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) c.2))
    =
        relHeight t (siteVertex L d o) (edgeMidpoint c.2) := by
      rw [relHeight, relHeight, htime]
      congr 1
      rw [upper_shift_midpoint]
      simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    simp only [pairRegion, Set.mem_ofPred_eq, Bool.true_eq_false, false_and,
      false_or, true_and, Equiv.symm_apply_apply, pairSite]
    change _ ↔ |(edgeMidpoint (edgeShift (siteShift L d o ō) c.2)).1 -
      (siteVertex L d ō).1| ≤ h * r ∧
      |relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) c.2))| ≤ D * W
    rw [htime, hheight]
    rfl

end FPPCurvature
