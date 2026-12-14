/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import Mathlib.Tactic.Linarith

/-! The shared-edge test in the two preserved bands (pl:4842, 4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Two tested walks share an edge in the selected preserved band. The radius is a whole
multiple of eight layer widths, so the band cuts are exact. -/
theorem splice_radius_shared_band (μ : PtNorm 1) (t : ℝ) {L d ρ : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (ω : Config 1) (ξ D₀ : ℝ) {n : ℕ}
    (hr : ((ρ : ℕ) : ℝ) * L = 8 * n * (L : ℝ)) (right : Bool)
    (htest : RadiusSharesEdges μ t L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      ξ D₀ (1 / 16) 4 ρ (siteVertex L d o) ω)
    (J : Fin 2) (P Q : FullWalk L pr.m)
    (hP : IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      ξ D₀ 4 ρ (siteVertex L d o) ω P.walk)
    (hQ : IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J)
      ξ D₀ 4 ρ (siteVertex L d o) ω Q.walk) :
    ∃ x ∈ walkEdgeSet P.walk, x ∈ walkEdgeSet Q.walk ∧
      (if right then scaledCut L ((ρ : ℝ) * L) o (1 / 4) ≤ layerOf L x ∧
          layerOf L x < scaledCut L ((ρ : ℝ) * L) o (3 / 8)
        else scaledCut L ((ρ : ℝ) * L) o (-3 / 8) ≤ layerOf L x ∧
          layerOf L x < scaledCut L ((ρ : ℝ) * L) o (-1 / 4)) := by
  let a : ℤ := if right then (o.1 : ℤ) + 2 * n else (o.1 : ℤ) - 3 * n
  let b : ℤ := if right then (o.1 : ℤ) + 3 * n else (o.1 : ℤ) - 2 * n
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hx : (0 : ℝ) ≤ (n : ℝ) * L := by positivity
  have ha : ((siteVertex L d o).1 : ℝ) - 4 * ((ρ : ℝ) * L) ≤ ((a * L : ℤ) : ℝ) := by
    cases right <;>
      simp only [siteVertex, cutSite, vtx, a, Bool.false_eq_true, ite_false, ite_true,
        Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, hr] <;> linarith
        only [hx]
  have hb : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d o).1 : ℝ) + 4 * ((ρ : ℝ) * L) := by
    cases right <;>
      simp only [siteVertex, cutSite, vtx, b, Bool.false_eq_true, ite_false, ite_true,
        Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, hr] <;> linarith
        only [hx]
  have hab : (1 / 16 : ℝ) * ((ρ : ℝ) * L) ≤ (((b - a) * L : ℤ) : ℝ) := by
    cases right <;>
      simp only [a, b, Bool.false_eq_true, ite_false, ite_true, Int.cast_mul, Int.cast_add,
        Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, hr] <;> linarith only [hx]
  obtain ⟨x, hxP, hxQ, hx₁, hx₂⟩ := htest J _ _ _ _ P.walk Q.walk hP hQ a b ha hb hab
  refine ⟨x, hxP, hxQ, ?_⟩
  have hcut (u : ℝ) (s : ℤ) (hs : u * (8 * n) = s) :
      scaledCut L ((ρ : ℝ) * L) o u = (o.1 : ℤ) + s := by
    apply upper_scaledCut_eq _ _ _ _ hL'.ne'
    rw [hr, ← hs]
    ring
  cases right
  · have h₁ := hcut (-3 / 8) (-3 * (n : ℤ)) (by push_cast; ring)
    have h₂ := hcut (-1 / 4) (-2 * (n : ℤ)) (by push_cast; ring)
    change scaledCut L ((ρ : ℝ) * L) o (-3 / 8) ≤ layerOf L x ∧
      layerOf L x < scaledCut L ((ρ : ℝ) * L) o (-1 / 4)
    refine ⟨?_, ?_⟩
    · rw [h₁]
      simpa only [a, Bool.false_eq_true, ite_false, neg_mul, sub_eq_add_neg] using hx₁
    · rw [h₂]
      simpa only [b, Bool.false_eq_true, ite_false, neg_mul, sub_eq_add_neg] using hx₂
  · have h₁ := hcut (1 / 4) (2 * (n : ℤ)) (by push_cast; ring)
    have h₂ := hcut (3 / 8) (3 * (n : ℤ)) (by push_cast; ring)
    simpa only [ite_true, h₁, h₂, a, b] using And.intro hx₁ hx₂

end FPPCurvature
