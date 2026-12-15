/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.SharedBand
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.PreservedEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.BandEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors

/-! Locating the shared edge in the two window pieces that will be exchanged. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At the left window the preserved shared edge is in both prefixes; at the right window it is
in both suffixes. The two walks tested in the original sample are the restored walk and the
optimizer through the original prescribed site. -/
theorem splice_shared_window_pieces (μ : PtNorm 1) (t : ℝ) {L d ρ : ℕ} (hL : 1 ≤ L)
    (pe pf : LayerProblem) (oe of : Site) (ω : Config 1) (ξ D₀ : ℝ) {n s : ℕ}
    (hr : (ρ : ℝ) * L = 8 * n * (L : ℝ)) (hs : s ≤ 2 * n) (right : Bool)
    (htest : RadiusSharesEdges μ t L 0 pf.m (problemInitPrice μ t pf) (problemFinalPrice μ t pf)
      ξ D₀ (1 / 16) 4 ρ (siteVertex L d of) ω) (J : Fin 2)
    (R V' : FullWalk L pf.m)
    (hR : IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
      ξ D₀ 4 ρ (siteVertex L d of) ω R.walk)
    (hV' : IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
      ξ D₀ 4 ρ (siteVertex L d of) ω V'.walk)
    (V : FullWalk L pe.m) {κ : OptionKind} (U : OptionWalk L d pe.m oe.1 κ)
    (hU : V.walk.darts = (U.pre.darts ++ U.mid.darts) ++ U.post.darts)
    (hband : ∀ x : Edge 1, InBands L ((ρ : ℝ) * L) oe x →
      (x ∈ walkEdgeSet U.pre ∨ x ∈ walkEdgeSet U.post ↔
        edgeShift (siteShift L d oe of) x ∈ walkEdgeSet R.walk))
    {ce cf y z : ℤ}
    (hce : ce = if right then (oe.1 : ℤ) + s else (oe.1 : ℤ) - s)
    (hcf : cf = if right then (of.1 : ℤ) + s else (of.1 : ℤ) - s)
    (p : (latticeGraph 1).Walk (cutSite L 0 V.y₀) (cutSite L ce y))
    (q : (latticeGraph 1).Walk (cutSite L ce y) (cutSite L pe.m V.y₁))
    (p' : (latticeGraph 1).Walk (cutSite L 0 V'.y₀) (cutSite L cf z))
    (q' : (latticeGraph 1).Walk (cutSite L cf z) (cutSite L pf.m V'.y₁))
    (hp : IsLayeredWalk L 0 ce p) (hq : IsLayeredWalk L ce pe.m q)
    (hp' : IsLayeredWalk L 0 cf p') (hq' : IsLayeredWalk L cf pf.m q')
    (hVpq : V.walk = p.append q) (hV'pq : V'.walk = p'.append q') :
    let k : ℤ := (oe.1 : ℤ) - of.1
    let v : ℤ := (oe.2 - of.2) * d
    ∃ x : Edge 1, (if right then x ∈ walkEdgeSet q ∧ x ∈ walkEdgeSet (upperShiftWalk k v q')
      else x ∈ walkEdgeSet p ∧ x ∈ walkEdgeSet (upperShiftWalk k v p')) ∧
      (if right then ce ≤ layerOf L x ∧ layerOf L x < (oe.1 : ℤ) + 3 * n
      else (oe.1 : ℤ) - 3 * n ≤ layerOf L x ∧ layerOf L x < ce) := by
  dsimp only
  obtain ⟨x, hxR, hxV', hb⟩ :=
    splice_radius_shared_band μ t hL pf of ω ξ D₀ hr right htest J R V' hR hV'
  have hn := (splice_edge_layer_bounds R.walk R.layered hxR).1
  have hb' : (scaledCut L ((ρ : ℝ) * L) of (-3 / 8) ≤ layerOf L x ∧
      layerOf L x < scaledCut L ((ρ : ℝ) * L) of (-1 / 4)) ∨
      (scaledCut L ((ρ : ℝ) * L) of (1 / 4) ≤ layerOf L x ∧
      layerOf L x < scaledCut L ((ρ : ℝ) * L) of (3 / 8)) := by
    cases right
    · exact Or.inl hb
    · exact Or.inr hb
  obtain ⟨hxV, hxlayer⟩ :=
    splice_restored_edge_in_full hL oe of _ R V U hU hband hxR hn hb'
  let xE := edgeShift (siteShift L d of oe) x
  change xE ∈ walkEdgeSet V.walk at hxV
  change layerOf L xE = _ at hxlayer
  rw [hVpq] at hxV
  rw [hV'pq] at hxV'
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hcut (u : ℝ) (s : ℤ) (hs : u * (8 * n) = s) :
      scaledCut L ((ρ : ℝ) * L) of u = (of.1 : ℤ) + s := by
    apply upper_scaledCut_eq _ _ _ _ hL'.ne'
    rw [hr, ← hs]
    ring
  refine ⟨xE, ?_, ?_⟩
  · cases right
    · change xE ∈ walkEdgeSet p ∧ xE ∈ walkEdgeSet (upperShiftWalk _ _ p')
      have h₂ := hcut (-1 / 4) (-2 * (n : ℤ)) (by push_cast; ring)
      have hh := (show _ ∧ layerOf L x < scaledCut L ((ρ : ℝ) * L) of (-1 / 4) from hb).2
      rw [h₂] at hh
      refine ⟨splice_edge_in_prefix p q hq hxV (by
        simp only [Bool.false_eq_true, ite_false] at hce
        omega),
        (splice_edge_mem_upperShift _ _ p' x).mpr ?_⟩
      apply splice_edge_in_prefix p' q' hq' hxV'
      simp only [Bool.false_eq_true, ite_false] at hcf
      omega
    · change xE ∈ walkEdgeSet q ∧ xE ∈ walkEdgeSet (upperShiftWalk _ _ q')
      have h₁ := hcut (1 / 4) (2 * (n : ℤ)) (by push_cast; ring)
      have hh := (show scaledCut L ((ρ : ℝ) * L) of (1 / 4) ≤ layerOf L x ∧ _ from hb).1
      rw [h₁] at hh
      refine ⟨splice_edge_in_suffix p q hp hxV (by simp only [ite_true] at hce; omega),
        (splice_edge_mem_upperShift _ _ q' x).mpr ?_⟩
      exact splice_edge_in_suffix p' q' hp' hxV' (by simp only [ite_true] at hcf; omega)
  · cases right
    · change (oe.1 : ℤ) - 3 * n ≤ layerOf L xE ∧ layerOf L xE < ce
      have h₁ := hcut (-3 / 8) (-3 * (n : ℤ)) (by push_cast; ring)
      have h₂ := hcut (-1 / 4) (-2 * (n : ℤ)) (by push_cast; ring)
      change scaledCut L ((ρ : ℝ) * L) of (-3 / 8) ≤ layerOf L x ∧
        layerOf L x < scaledCut L ((ρ : ℝ) * L) of (-1 / 4) at hb
      rw [h₁, h₂] at hb
      simp only [Bool.false_eq_true, ite_false] at hce
      omega
    · change ce ≤ layerOf L xE ∧ layerOf L xE < (oe.1 : ℤ) + 3 * n
      have h₁ := hcut (1 / 4) (2 * (n : ℤ)) (by push_cast; ring)
      have h₂ := hcut (3 / 8) (3 * (n : ℤ)) (by push_cast; ring)
      change scaledCut L ((ρ : ℝ) * L) of (1 / 4) ≤ layerOf L x ∧
        layerOf L x < scaledCut L ((ρ : ℝ) * L) of (3 / 8) at hb
      rw [h₁, h₂] at hb
      simp only [ite_true] at hce
      omega

end FPPCurvature
