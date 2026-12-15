/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-! The center test and the two height comparisons used to place the windows (pl:4869). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A walk within one scaled unit of its minimum has the tested transverse bound if it visits
a window inside the central box. -/
theorem splice_test_range_at_cut (μ : PtNorm 1) (t r D₀ D₁ : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (ω : RSample) (hcenter : CenterBound μ t L d pr o r D₁ ω)
    (hD : D₁ ≤ D₀) (J : Cls) (W : FullWalk L pr.m) {c : ℕ} (hc : c ≤ pr.m)
    (hcost : fullValue μ t L pr J (primaryField ω) W ≤
      levelMin μ t L pr J (primaryField ω) + (scaleR μ r t : EReal))
    (hU : |scaledU (siteVertex L d o) r (cutSite L c (walkCutHeight L c W.walk))| ≤ 1 / 16)
    (hY : |scaledY μ t (siteVertex L d o) r (cutSite L c (walkCutHeight L c W.walk))| ≤ 1) :
    ∀ v ∈ W.walk.support, |scaledU (siteVertex L d o) r v| ≤ 8 →
      |scaledY μ t (siteVertex L d o) r v| ≤ D₀ := by
  have he := sep_cutPoint_eq hL W (Int.natCast_nonneg c) (by exact_mod_cast hc)
  obtain ⟨h, _, _⟩ := hcenter J W hcost ⟨c, he ▸ hU, he ▸ hY⟩
  intro v hv hUv
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
  have hi' : i ≤ W.walk.length := by simpa only [Walk.length_support, Nat.lt_succ_iff] using hi
  rw [← hvi, Walk.support_getElem_eq_getVert] at hUv ⊢
  exact (h i hi' hUv).trans hD

/-- The window, restored and witness heights satisfy the triangle inequality at the tested cut. -/
theorem splice_window_height_of_diameter {w restored witness b η : ℝ}
    (h₁ : |w - restored| ≤ η) (h₂ : |restored - witness| ≤ b / 10) (h₃ : |witness| ≤ η)
    (hη : η ≤ b / 20) (hb : 0 ≤ b) :
    |w| ≤ b := by
  have h := abs_add_le (w - restored) (restored - witness + witness)
  rw [show w - restored + (restored - witness + witness) = w by ring] at h
  have h' := abs_add_le (restored - witness) witness
  linarith only [h, h', h₁, h₂, h₃, hη, hb]

end FPPCurvature
