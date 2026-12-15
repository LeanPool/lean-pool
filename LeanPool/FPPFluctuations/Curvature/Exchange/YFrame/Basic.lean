/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame

/-! Box visits detected from a change of primary weight in the exchange frame. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- In the frame, a dart of any walk whose edge carries a changed primary weight of the assignment
(changed pair versus unchanged pair, same completion) visits the box of some row, and that edge
lies in the row's layers (AUD-P4c P3: the marks of y:hit, pl:4815). -/
theorem MatchFrame.exists_visitsBox_of_ne (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ)
    (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ) (S : Fin 4 → ℝ)
    (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1)) (r : ℕ) (o ō : Site)
    (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
    (z z' ζ : PairSample) (e f : Bool)
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw
      z z' ζ e f)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (d : (latticeGraph 1).Dart)
    (hd : d ∈ p.darts)
    (hne : primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
        (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)) ⟨d.edge, d.edge_mem⟩ ≠
      primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
        (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z ζ)) ⟨d.edge, d.edge_mem⟩) :
    ∃ i : Fin 4, VisitsBox (k ^ 19) (box i) p ∧
      (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ layerBand (k ^ 19) (rowCut (k ^ 19) r (pairSite o ō e) i)
        (rowCut (k ^ 19) r (pairSite o ō e) i + rowLayers (k ^ 19) r i) := by
  classical
  unfold MatchFrame at hF
  obtain ⟨_, _, _, _, _, _, hsupport, hconfinement⟩ := hF
  let x : Edge 1 := ⟨d.edge, d.edge_mem⟩
  have hbox : ∃ i : Fin 4, x ∈ edgesWithin (k ^ 19) (box i) := by
    by_contra h
    exact hne (hconfinement x (fun i hi => h ⟨i, hi⟩))
  obtain ⟨i, hx⟩ := hbox
  have htail : d.fst ∈ d.edge := Sym2.mem_mk_left _ _
  exact ⟨i, ⟨d, hd, x, hx, hx.1, rfl, d.fst, htail, htail, hx.2 d.fst htail⟩,
    (hsupport i x hx).1⟩

end FPPCurvature
