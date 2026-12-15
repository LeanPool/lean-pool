/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.YFrame.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Tactic.Linarith

/-! Field agreement outside the refilled hole and along box-free walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Completion leaves the original assignment weights outside the hole. This applies to every
coordinate kind, including coordinates used by the option modification. -/
private theorem restore_assignment_completion_outside {H C : Set RCoord} (hHC : H ⊆ C)
    (a : Vertex 1) (e f : Bool) (z ζ : PairSample) (c : RCoord) (hc : (e, c) ∉ pairRegion H a) :
    assignment C a e f (completion H a z ζ) c = assignment C a e f z c := by
  change (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ)) (e, c) =
    (if e = f then z else regionSwap C a z) (e, c)
  split
  · exact refill_apply_of_notMem _ _ hc
  · rw [regionSwap_completion hHC]
    exact refill_apply_of_notMem _ _ hc

/-- On any walk avoiding every box the changed completed assignment has the same primary
weights as the unchanged completed assignment. -/
theorem restore_primary_eq_of_no_box {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p)
    (dart : (latticeGraph 1).Dart) (hd : dart ∈ p.darts) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let x := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D x
    let H := scaledBox t r (scaleW μ r t) h D x
    primaryField (assignment C a e f (completion H a z' ζ)) ⟨dart.edge, dart.edge_mem⟩ =
      primaryField (assignment C a e f (completion H a z ζ)) ⟨dart.edge, dart.edge_mem⟩ := by
  dsimp only
  by_contra hn
  obtain ⟨i, hv, _⟩ := hF.exists_visitsBox_of_ne μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f p dart hd hn
  exact hno i hv

/-- A layer wholly outside the completed time band reads the old assignment on all of its
coordinates. Strict midpoint bounds handle the interface layers at both cuts. -/
theorem restore_assignment_eq_off_hole_layers (t r W h D : ℝ) (L d : ℕ) (o ō : Site)
    (e f : Bool) (z ζ : PairSample) (hL : 1 ≤ L) (hr : 0 ≤ r) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * L) (c : RCoord)
    (he : ¬ IsJoiningVertical L c.2)
    (hband : ¬ ((pairSite o ō e).1 - s ≤ layerOf L c.2 ∧ layerOf L c.2 < (pairSite o ō e).1 + s)) :
    let a := siteShift L d o ō
    let x := siteVertex L d o
    let C := scaledBox t r W 1 D x
    let H := scaledBox t r W h D x
    assignment C a e f (completion H a z ζ) c = assignment C a e f z c := by
  dsimp only
  apply restore_assignment_completion_outside (scaledBox_subset_scaledBox
    (mul_le_mul_of_nonneg_right hh hr) le_rfl)
  rw [upper_pairRegion_scaledBox_iff]
  intro hx
  let i := layerOf L c.2
  let oe := pairSite o ō e
  have hm := upper_layer_midpoint_strict hL i c.2 ⟨he, rfl⟩
  have ht := abs_le.mp hx.1
  change - (h * r) ≤ (edgeMidpoint c.2).1 - ((siteVertex L d oe).1 : ℝ) ∧
    (edgeMidpoint c.2).1 - ((siteVertex L d oe).1 : ℝ) ≤ h * r at ht
  change ¬ ((oe.1 : ℤ) - s ≤ i ∧ i < (oe.1 : ℤ) + s) at hband
  simp only [hs, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast] at ht
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hm
  have hL₀ : (0 : ℝ) ≤ L := by positivity
  apply hband
  constructor
  · by_contra! h
    have h' : (i : ℝ) + 1 ≤ (oe.1 : ℝ) - s := by
      exact_mod_cast (show i + 1 ≤ (oe.1 : ℤ) - s by omega)
    have h' := mul_le_mul_of_nonneg_right h' hL₀
    linarith only [h', hm.2, ht.1]
  · by_contra! h
    have h' : (oe.1 : ℝ) + s ≤ (i : ℝ) := by exact_mod_cast h
    have h' := mul_le_mul_of_nonneg_right h' hL₀
    linarith only [h', hm.1, ht.2]

end FPPCurvature
