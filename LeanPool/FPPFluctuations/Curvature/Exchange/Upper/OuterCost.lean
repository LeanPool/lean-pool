/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assignment
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import Mathlib.Tactic.Linarith

/-! The outside pieces of a competitor do not increase in cost. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A walk of whole layers strictly outside the swap times incurs at most its original cost
under a coordinatewise decrease followed by an admissible-location refill and assignment. -/
theorem upper_outer_cost_le (μ : PtNorm 1) (t r W h D : ℝ) (L d : ℕ)
    (hL : 1 ≤ L) (hr : 0 ≤ r) (hh : h ≤ 1) (o ō : Site)
    (z z' ζ : PairSample) (e f : Bool) (hle : ∀ c, z' c ≤ z c)
    {a b : ℤ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk L a b p)
    (hside : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d (pairSite o ō e)).1 : ℝ) - r ∨
      ((siteVertex L d (pairSite o ō e)).1 : ℝ) + r ≤ ((a * L : ℤ) : ℝ)) :
    kernelCost μ t
      (primaryField (assignment (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) e f
        (completion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) z' ζ))) p ≤
      kernelCost μ t (primaryField (sampleOf e z)) p := by
  apply upper_kernelCost_le_on_darts
  intro dart hd
  let x : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
  let i := layerOf L x
  have hi : a ≤ i ∧ i < b := (hp.1 dart hd).2
  have hm := upper_layer_midpoint_strict hL i x ⟨(hp.1 dart hd).1, rfl⟩
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have ha : ((a * L : ℤ) : ℝ) ≤ ((i * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right hi.1 hL₀
  have hb : (((i + 1) * L : ℤ) : ℝ) ≤ ((b * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right (show i + 1 ≤ b by omega) hL₀
  have hfar : r < |(edgeMidpoint x).1 - ((siteVertex L d (pairSite o ō e)).1 : ℝ)| := by
    rw [lt_abs]
    rcases hside with hleft | hright
    · exact Or.inr (by linarith only [hm.2, hb, hleft])
    · exact Or.inl (by linarith only [hm.1, ha, hright])
  have hout : (e, (WeightKind.primary, x)) ∉
      pairRegion (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) := by
    intro hc
    exact hfar.not_ge (by simpa only [one_mul] using
      ((upper_pairRegion_scaledBox_iff L d o ō t r W 1 D e _).mp hc).1)
  have hc := upper_assignment_outside
    (scaledBox_subset_scaledBox (mul_le_mul_of_nonneg_right hh hr) le_rfl) e f z' ζ _ hout
  change _ ≤ z (e, (WeightKind.primary, x))
  rw [show primaryField (assignment (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō)
      e f (completion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) z' ζ)) x =
      z' (e, (WeightKind.primary, x)) from hc]
  exact hle _

end FPPCurvature
