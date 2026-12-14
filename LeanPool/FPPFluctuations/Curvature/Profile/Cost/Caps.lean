/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Mesh
public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Chord
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Caps in both orientations and the comparison between inner or outer anchors. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Failure of either cap test at the given anchor. -/
def profileCostCapEvent (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (m w θ U : ℝ) (u : Vertex 1) : Set (Config 1) :=
  {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - m| ≤ θ * m ∧ |lineOffset t 0 d| ≤ θ * w ∧
    (U < intFreeCost μ t b q hq ω u (u + d) ∨ U < intFreeCost μ t b q hq ω (u - d) u)}

/-- Reduced passage time in the tangent coordinates. -/
noncomputable def profileCostFree (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (x y : Vertex 1) : ℝ :=
  (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)

theorem profileCost_free_triangle (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (x y z : Vertex 1) :
    profileCostFree μ t ω x z ≤ profileCostFree μ t ω x y + profileCostFree μ t ω y z :=
  profileCost_reduced_triangle μ t _ ω x y z

/-- The good cap event supplies the connecting cost for the selected orientation. -/
theorem profileCost_mesh_cap (μ : PtNorm 1) {m t w A θ q b U : ℝ}
    (hm : 0 < m) (hw : 0 < w) (hA : 0 < A) (hθ : 0 < θ) (hq : 0 < q)
    (htime : 1 ≤ θ * m) (hheight : 1 ≤ θ * (A * w))
    (hsec : |b - deriv (slopeCost μ) t| ≤ q / w)
    (a : ℤ) (h : ℝ) (ω : Config 1) (x : Vertex 1) (back : Bool) :
    let i := profileCostMeshIndex a h t m (A * w) (θ / 2) x
    let u := profileCostMeshAnchor a h t m (A * w) (θ / 2) i back
    ω ∉ profileCostCapEvent μ t b q hq m (A * w) θ U u →
    (if back then profileCostFree μ t ω u x else profileCostFree μ t ω x u) ≤ (U + θ * A) * q := by
  dsimp only
  let i := profileCostMeshIndex a h t m (A * w) (θ / 2) x
  let u := profileCostMeshAnchor a h t m (A * w) (θ / 2) i back
  intro hgood
  change ω ∉ profileCostCapEvent μ t b q hq m (A * w) θ U u at hgood
  have H := profileCost_mesh_cover (t := t) hm (mul_pos hA hw) hθ htime hheight a h x back
  cases back
  · have hh : |((u - x).1 : ℝ) - m| ≤ θ * m ∧ |lineOffset t 0 (u - x)| ≤ θ * (A * w) := H
    have hv : intFreeCost μ t b q hq ω x u ≤ U := by
      by_contra! hbad
      exact hgood ⟨u - x, hh.1, hh.2, Or.inr (by rwa [sub_sub_cancel])⟩
    exact profileCost_cap_tangent_le μ t b hq hw hsec ω x u (by simpa only [mul_assoc] using hh.2)
      hv
  · have hh : |((x - u).1 : ℝ) - m| ≤ θ * m ∧ |lineOffset t 0 (x - u)| ≤ θ * (A * w) := H
    have hv : intFreeCost μ t b q hq ω u x ≤ U := by
      by_contra! hbad
      exact hgood ⟨x - u, hh.1, hh.2, Or.inl (by rwa [add_sub_cancel])⟩
    exact profileCost_cap_tangent_le μ t b hq hw hsec ω u x (by simpa only [mul_assoc] using hh.2)
      hv

/-- The choice of direction only changes the sign of the cap displacement. -/
theorem profileCost_mesh_offsets {m t w θ : ℝ}
    (hm : 0 < m) (hw : 0 < w) (hθ : 0 < θ)
    (htime : 1 ≤ θ * m) (hheight : 1 ≤ θ * w)
    (a : ℤ) (h : ℝ) (x : Vertex 1) (back : Bool) :
    let i := profileCostMeshIndex a h t m w (θ / 2) x
    let u := profileCostMeshAnchor a h t m w (θ / 2) i back
    |((u - x).1 : ℝ)| ≤ (1 + θ) * m ∧ |lineOffset t 0 (u - x)| ≤ θ * w := by
  dsimp only
  let u := profileCostMeshAnchor a h t m w (θ / 2) (profileCostMeshIndex a h t m w (θ / 2) x) back
  have H := profileCost_mesh_cover (t := t) hm hw hθ htime hheight a h x back
  have aux {r : ℝ} (hr : |r - m| ≤ θ * m) : |r| ≤ (1 + θ) * m := by
    have hh := abs_add_le (r - m) m
    rw [sub_add_cancel, abs_of_pos hm] at hh
    linarith only [hh, hr, show (1 + θ) * m = m + θ * m by ring]
  cases back
  · exact ⟨aux H.1, H.2⟩
  · have hh : |((x - u).1 : ℝ) - m| ≤ θ * m ∧ |lineOffset t 0 (x - u)| ≤ θ * w := H
    have htime' : ((u - x).1 : ℝ) = -((x - u).1 : ℝ) := by
      simp only [Prod.fst_sub, Int.cast_sub]
      ring
    have hspace : lineOffset t 0 (u - x) = -lineOffset t 0 (x - u) := by
      simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    change |((u - x).1 : ℝ)| ≤ _ ∧ |lineOffset t 0 (u - x)| ≤ _
    rw [htime', hspace, abs_neg, abs_neg]
    exact ⟨aux hh.1, hh.2⟩

end FPPCurvature
