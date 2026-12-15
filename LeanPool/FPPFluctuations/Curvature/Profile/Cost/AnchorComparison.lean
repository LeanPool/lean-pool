/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Caps
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the reduced norm and the free time using the two rounded anchors. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Cap and chord tests, with the chord restricted to the widened slope chart. -/
noncomputable def profileCostChordEvent (μ : PtNorm 1) (t n w e : ℝ)
    (u z : Vertex 1) : Set (Config 1) :=
  if 0 < (z - u).1 ∧ |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ 2 * (5 / 4) then
    {ω | e * (intTimeFactor (((z - u).1 : ℝ) / n) + Real.sqrt |lineOffset t 0 (z - u) / w|) <
      |profileCostFree μ t ω u z - profileK μ t ((z - u).1 : ℝ) (lineOffset t 0 (z - u))|}
  else ∅

theorem profileCost_chord_event_measure (μ : PtNorm 1) (P : Measure (Config 1))
    (t n w e v : ℝ) (u z : Vertex 1)
    (hp : ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * (5 / 4) →
      P {ω | e * (intTimeFactor ((m : ℝ) / n) + Real.sqrt (|(j - t * m) / w|)) <
        |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
          m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))) :
    P (profileCostChordEvent μ t n w e u z) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  unfold profileCostChordEvent
  split
  · rename_i h
    exact profileCost_measure_chord μ t n w e v _ u z h.1 hp h.2
  · simp only [measure_empty, zero_le]

/-- The anchor displacement stays in the chart and its fluctuation factor is controlled by the
original pair.
-/
theorem profileCost_anchor_geometry (μ : PtNorm 1) {n t A θ B : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hA' : A ≤ 1 / 100) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 32)
    (hw : scaleW μ n t ≤ n) (ht : |t| ≤ 5 / 4)
    (htime : 1 ≤ θ * (A * n)) (hheight : 1 ≤ θ * (A * scaleW μ n t))
    (a : ℤ) (h : ℝ) (x y : Vertex 1) (back : Bool)
    (hl : n / 2 ≤ ((y - x).1 : ℝ)) (hl' : ((y - x).1 : ℝ) ≤ 4 * n)
    (hnear : |lineOffset t 0 (y - x)| ≤ (1 / 16) * ((y - x).1 : ℝ))
    (hB : 1 ≤ B) (hBW : |lineOffset t 0 (y - x)| ≤ B * scaleW μ n t) :
    let w := scaleW μ n t
    let i := profileCostMeshIndex a h t (A * n) (A * w) (θ / 2)
    let u := profileCostMeshAnchor a h t (A * n) (A * w) (θ / 2) (i x) back
    let z := profileCostMeshAnchor a h t (A * n) (A * w) (θ / 2) (i y) (!back)
    |((z - u).1 : ℝ) - ((y - x).1 : ℝ)| ≤ (3 * A) * n ∧
    |lineOffset t 0 (z - u) - lineOffset t 0 (y - x)| ≤ (3 * A) * B * w ∧
    (0 < (z - u).1 ∧ |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ 2 * (5 / 4)) ∧
    intTimeFactor (((z - u).1 : ℝ) / n) + Real.sqrt |lineOffset t 0 (z - u) / w| ≤
      5 * Real.sqrt B := by
  dsimp only
  let w := scaleW μ n t
  let i := profileCostMeshIndex a h t (A * n) (A * w) (θ / 2)
  let u := profileCostMeshAnchor a h t (A * n) (A * w) (θ / 2) (i x) back
  let z := profileCostMeshAnchor a h t (A * n) (A * w) (θ / 2) (i y) (!back)
  have hw₀ := scaleW_pos μ hn t
  have hm := mul_pos hA hn
  obtain ⟨hu, huy⟩ := profileCost_mesh_offsets (t := t) hm (mul_pos hA hw₀) hθ htime hheight a h x
    back
  obtain ⟨hz, hzy⟩ := profileCost_mesh_offsets (t := t) hm (mul_pos hA hw₀) hθ htime hheight a h y
    (!back)
  obtain ⟨hL, hY⟩ := profileCost_chord_change t x y u z hu hz huy hzy
  let l := ((y - x).1 : ℝ)
  let l' := ((z - u).1 : ℝ)
  let r := lineOffset t 0 (y - x)
  let r' := lineOffset t 0 (z - u)
  have hL' : |l' - l| ≤ 3 * A * n := hL.trans (by
    have H := mul_le_mul_of_nonneg_right hθ' hm.le
    linarith only [H, hm, show 3 * A * n = 3 * (A * n) by ring,
      show 2 * ((1 + θ) * (A * n)) = 2 * (A * n) + 2 * (θ * (A * n)) by ring])
  have hY' : |r' - r| ≤ w / 16 := hY.trans (by
    have H := mul_le_mul_of_nonneg_right hθ' (mul_pos hA hw₀).le
    have HA := mul_le_mul_of_nonneg_right (show A ≤ 1 by linarith only [hA']) hw₀.le
    linarith only [H, HA])
  have hl₀ : n / 3 ≤ l' := by
    have H := mul_le_mul_of_nonneg_right (show 3 * A ≤ 3 / 100 by linarith only [hA']) hn.le
    linarith only [H, hl, (abs_le.mp hL').1, hn]
  have hl₁ : l' ≤ 5 * n := by
    have H := mul_le_mul_of_nonneg_right (show 3 * A ≤ 3 / 100 by linarith only [hA']) hn.le
    linarith only [H, hl', (abs_le.mp hL').2, hn]
  have hp : 0 < l' := by linarith only [hl₀, hn]
  have hrel := abs_add_le (r' - r) r
  rw [sub_add_cancel] at hrel
  have hRw : |r'| ≤ (B + 1) * w := by
    change |r| ≤ B * w at hBW
    linarith only [hrel, hY', hBW, hw₀, show (B + 1) * w = B * w + w by ring]
  have hSlope : |r'| ≤ (5 / 4) * l' := by
    change |r| ≤ 1 / 16 * l at hnear
    change w ≤ n at hw
    linarith only [hrel, hY', hnear, hl', hl₀, hw, hn]
  refine ⟨hL', hY.trans ?_, ⟨by change 0 < (z - u).1; exact_mod_cast (show 0 < ((z - u).1 : ℝ) from
    hp), ?_⟩,
    profileCost_chord_factor hn hw₀ hp.le hl₁ hRw hB⟩
  · have hθa : 2 * θ * A ≤ 3 * A :=
      mul_le_mul_of_nonneg_right (by linarith only [hθ']) hA.le
    have hab : 3 * A ≤ 3 * A * B := le_mul_of_one_le_right (by positivity) hB
    have hj := mul_le_mul_of_nonneg_right (hθa.trans hab) hw₀.le
    simpa only [mul_assoc] using hj
  · exact (profileCost_chord_slope_le u z hp hSlope).trans
      (by linarith only [ht])

end FPPCurvature
