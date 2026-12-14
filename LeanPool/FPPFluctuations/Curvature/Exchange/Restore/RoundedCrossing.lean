/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Connectors
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Motion
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith

/-! Rounding and the central height estimate for the ordinary replacement of the hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Choose the rounded exit height for the ordinary crossing and bound its central height
using the motion estimate. The exit and center estimates are relative to the exact entry site. -/
theorem restore_rounded_crossing {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1) (ω : Config 1)
    {a c b y : ℤ} (hab : a < b) (hr : 0 < r)
    (hW : 1 ≤ scaleW μ r t) {M T E δ : ℝ} :
    let U := scaledU O r
    let Y := scaledY μ t O r
    let x := cutSite L a y
    |Y x| ≤ M →
    (((b - a : ℤ) : ℝ) * L) / r ≤ δ →
    (∀ w : ℤ, |lineOffset t 0 (cutSite L b w - x)| ≤ 1 → |Y (cutSite L b w)| ≤ M + 1 →
      ∃ q : (latticeGraph 1).Walk x (cutSite L b w), IsLayeredWalk L a b q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ T) →
    (∀ (w : ℤ) (q : (latticeGraph 1).Walk x (cutSite L b w)), IsLayeredWalk L a b q →
      |Y (cutSite L b w)| ≤ M + 1 → reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ T →
      ∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ δ → |Y (q.getVert j) - Y (q.getVert i)| ≤ E) →
    ∃ (w : ℤ) (q : (latticeGraph 1).Walk x (cutSite L b w)),
      IsLayeredWalk L a b q ∧ reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ T ∧
      |Y (cutSite L b w) - Y x| ≤ 1 / (2 * scaleW μ r t) ∧
      (∀ v ∈ q.support, |Y v| ≤ M + E) ∧ |Y (cutPoint L c q) - Y x| ≤ E := by
  intro U Y x hx hδ hcross hmotion
  let w := round ((y : ℝ) + t * (((b - a : ℤ) : ℝ) * L))
  have hW₀ := zero_lt_one.trans_le hW
  have hoff := restore_equal_height_scaled μ t r L O a b y hW₀
  have hround : |Y (cutSite L b w) - Y x| ≤ 1 / (2 * scaleW μ r t) := hoff
  have hround' : 1 / (2 * scaleW μ r t) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith only [hW])
  have hy : |Y (cutSite L b w)| ≤ M + 1 := by
    have hh := abs_sub_le (Y (cutSite L b w)) (Y x) 0
    simp only [sub_zero] at hh
    exact hh.trans (by simpa only [add_comm] using add_le_add (hround.trans hround') hx)
  obtain ⟨q, hq, hcost⟩ := hcross w ((restore_equal_height_round t L a b y).trans (by norm_num)) hy
  have htime v (hv : v ∈ q.support) : |U v - U x| ≤ δ := by
    have hL' : (0 : ℤ) < L := by omega
    have hne : ¬ q.Nil := by
      intro hn
      have hh := congrArg Prod.fst hn.eq
      change a * (L : ℤ) = b * L at hh
      exact ((mul_lt_mul_iff_left₀ hL').mpr hab).ne hh
    obtain ⟨hlo, hhi⟩ := compact_walk_columns hL q hq hne v hv
    have hu : 0 ≤ U v - U x := sub_nonneg.mpr ((restore_scaledU_le_iff O x v hr).mpr hlo)
    rw [abs_of_nonneg hu]
    refine le_trans
      (sub_le_sub_right ((restore_scaledU_le_iff O v (cutSite L b w) hr).mpr hhi) _) ?_
    have he : U (cutSite L b w) - U x = (((b - a : ℤ) : ℝ) * L) / r := by
      simp only [U, x, scaledU, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ←
      sub_div]
      congr 1
      ring
    exact he ▸ hδ
  obtain ⟨hheight, hcenter⟩ := restore_crossing_height (c := c) q U Y M E δ hx htime
    (hmotion w q hq hy hcost)
  exact ⟨w, q, hq, hcost, hround, hheight, hcenter⟩

end FPPCurvature
