/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkIndices
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Fields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Marks
import Mathlib.Tactic.Linarith

/-! Exterior darts retain their original weights even at an incident marked endpoint. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- A dart with no row visit and at least one endpoint outside the central mark set reads the
original field. This accounts for a retained piece whose final (or initial) vertex is marked. -/
theorem hit_primary_dart_eq_original {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℤ) (hs : (r : ℝ) = (s : ℝ) * (k ^ 19 : ℕ))
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (dart : (latticeGraph 1).Dart) (hd : ¬ IsJoiningVertical (k ^ 19) ⟨dart.edge, dart.edge_mem⟩)
    (hn : ¬ hitMarkedDart (k ^ 19) box dart)
    (x : Vertex 1) (hx : x ∈ dart.edge)
    (hcentral : let O := siteVertex (k ^ 19) (respShift μ k t) (pairSite o ō e)
      ¬ (|scaledU O r x| ≤ 1 ∧ |scaledY μ t O r x| ≤ D + 2)) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let X := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    primaryField (assignment C a e f (completion H a z' ζ)) ⟨dart.edge, dart.edge_mem⟩ =
      primaryField (sampleOf e z) ⟨dart.edge, dart.edge_mem⟩ := by
  dsimp only
  let edge : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
  have hno i (he : edge ∈ edgesWithin (k ^ 19) (box i)) : False := by
    have hu : dart.fst ∈ dart.edge := Sym2.mem_mk_left _ _
    exact hn ⟨i, edge, he, hd, rfl, dart.fst, hu, hu, he.2 _ hu⟩
  refine (hF.2.2.2.2.2.2.2 edge hno).trans
    (hit_assignment_outside_swap (scaledBox_subset_scaledBox
      (mul_le_mul_of_nonneg_right hh hr.le) le_rfl) _ _ _ _ _ ?_)
  rw [hit_pairRegion_scaledBox_iff]
  intro hxSwap
  let oe := pairSite o ō e
  have hmid := hxSwap.2.trans
    (mul_le_mul_of_nonneg_right (by linarith : D ≤ D + 1) (by linarith only [hW]))
  exact hcentral (hit_central_vertices_of_midpoint μ t r D (k ^ 19) (respShift μ k t) oe s hr hL hs
    ht hW edge hd (by simpa only [one_mul] using hxSwap.1) hmid x hx)

end FPPCurvature
