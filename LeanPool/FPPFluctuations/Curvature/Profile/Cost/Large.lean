/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Near
public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Raw
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Absorb
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.WindowIndex
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorption and the transfer from the integer mesh scale to the requested real scale. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Absorbed comparison from the near-slope mesh, at an integer scale comparable to the window
scale.
-/
theorem profileCost_measure_large (P : Measure (Config 1)) (μ : PtNorm 1)
    {A θ U D L ε k c δ u : ℝ} (hA : 0 < A) (hA' : A ≤ 1 / 100) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 32)
    (hU : 0 < U) (hD : 0 < D) (hL : 0 < L) (hε : 0 < ε) (hk : 0 < k) (hc : 0 < c)
    (hAL : L * (3 * A) ≤ ε / 2 * k) (hu : u ≤ 1 / 16) (huδ : 4 * u ≤ δ) :
    ∃ Btail C : ℝ, 0 < Btail ∧ 0 < C ∧
    ∀ {s n t a h z : ℝ}, 1 ≤ s → s ≤ n → n ≤ 2 * s → |t| ≤ 5 / 4 → 1 ≤ z →
    let q := scaleR μ n t
    let w := scaleW μ n t
    ∀ (hq : 0 < q), q ≤ 2 * scaleR μ s t → scaleW μ s t ≤ w → w ≤ n →
    1 ≤ θ * (A * n) → 1 ≤ θ * (A * w) → scaleU μ n t ≤ δ →
    ∀ b : ℝ, |b - deriv (slopeCost μ) t| ≤ q / w →
    (∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
      P (profileCostCapEvent μ t b q hq (A * n) (A * w) θ (U * v ^ 2) x) ≤ ENNReal.ofReal (U *
        Real.exp (-v))) →
    (∀ v : ℝ, 1 ≤ v → ∀ u v' : Vertex 1,
      P (profileCostChordEvent μ t n w (D * q * v ^ 2) u v') ≤ ENNReal.ofReal (Real.exp (-v))) →
    (∀ B : ℝ, 1 ≤ B → B * scaleU μ n t ≤ δ → ∀ l r l' r' : ℝ,
      n / 2 ≤ l → l ≤ 4 * n → |r| ≤ B * w →
      |l' - l| ≤ 3 * A * n → |r' - r| ≤ 3 * A * B * w →
      |profileK μ t l' r' - profileK μ t l r| ≤ L * (3 * A) * profileE μ t n B) →
    DifferentiableAt ℝ (slopeCost μ) t →
    (∀ B : ℝ, 1 ≤ B → B * scaleU μ n t ≤ δ → c * B * q ≤ profileE μ t n B) →
    (∀ B l r : ℝ, 1 < B → B * w = |r| → B * scaleU μ n t ≤ δ →
      n / 2 ≤ l → l ≤ 4 * n → k * profileE μ t n B ≤ profileK μ t l r) →
    P {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
      |lineOffset t 0 (y - x)| ≤ u * ((y - x).1 : ℝ) ∧
      let K := profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x))
      let err := C * (z + Real.log (profileH μ t h s x y)) ^ 4 * scaleR μ s t
      ε * K + err < |profileCostFree μ t ω x y - K|} ≤
      ENNReal.ofReal (Btail * Real.exp (-z)) := by
  obtain ⟨Btail, C, hBt, hC, hnear⟩ :=
    profileCost_measure_near (L := L) P μ hA hA' hθ hθ' hU hD
  obtain ⟨C', hC', habsorb⟩ := profileCost_absorb_near (mul_nonneg hL.le (by positivity)) hC hε hk
    hc hAL
  refine ⟨Btail, 2 * C', hBt, by positivity, ?_⟩
  intro s n t a h z hs hsn hns ht hz q w hq hq' hW hwn htime hheight hδ b hb hcap hchord hlip hd
    hpower hnorm
  refine (measure_mono ?_).trans
    (hnear (a := a) (h := h) hs hsn ht hz hq hW hwn htime hheight b hb hcap hchord δ hlip)
  rintro ω ⟨x, y, ⟨hx, hy, hl, hl'⟩, hclose, hbad⟩
  let l := ((y - x).1 : ℝ)
  let r := lineOffset t 0 (y - x)
  let K := profileK μ t l r
  let v := z + Real.log (profileH μ t h s x y)
  let B := max 1 (|r| / w)
  have hn := (zero_lt_one.trans_le hs).trans_le hsn
  have hw : 0 < w := scaleW_pos μ hn t
  have hnL : n / 2 ≤ l := by linarith only [hns, hl]
  have hnL' : l ≤ 4 * n := by linarith only [hl', hsn]
  have hl₀ : 0 < l := (zero_lt_one.trans_le hs).trans_le hl
  have hK : 0 ≤ K := profileCost_K_nonneg μ hd hl₀.le r
  have hB : 1 ≤ B := le_max_left _ _
  have hev : 1 ≤ v :=
    hz.trans (le_add_of_nonneg_right (Real.log_nonneg (profileCost_one_le_H μ (zero_lt_one.trans_le
      hs) t h x y)))
  have heq : |r| / w * scaleU μ n t = |r| / n := by
    change |r| / w * (w / n) = _
    field_simp
  have hsmall : B * scaleU μ n t ≤ δ := by
    change max 1 (|r| / w) * scaleU μ n t ≤ δ
    rw [max_mul_of_nonneg _ _ (scaleU_pos μ hn t).le, one_mul, heq, max_le_iff]
    refine ⟨hδ, (div_le_iff₀ hn).mpr ?_⟩
    change |r| ≤ u * l at hclose
    -- The bound on the physical slope gives a bound in rescaled units.
    by_cases h : 0 ≤ u
    · exact hclose.trans ((mul_le_mul_of_nonneg_left hnL' h).trans (by
        have H := mul_le_mul_of_nonneg_right huδ hn.le
        linarith only [H, show u * (4 * n) = 4 * u * n by ring]))
    · exact False.elim ((not_le_of_gt (mul_neg_of_neg_of_pos (lt_of_not_ge h) hl₀))
        ((abs_nonneg r).trans hclose))
  have hslope : |r| ≤ 1 / 16 * l := hclose.trans (mul_le_mul_of_nonneg_right hu hl₀.le)
  refine ⟨x, y, hx, hy, hnL, hnL', hslope, hsmall, ?_⟩
  have HH := habsorb (E := profileE μ t n B) hq hK hB hev
    (fun h => by rw [h, profileE, one_mul]; exact mul_secondDiff_scaleU μ hn t)
    (fun h => by
      have hh : B * w = |r| := by
        have hle : 1 ≤ |r| / w := by
          by_contra! hle
          have he : B = 1 := max_eq_left hle.le
          exact h.ne he.symm
        change max 1 (|r| / w) * w = _
        rw [max_eq_right hle, div_mul_cancel₀ _ hw.ne']
      exact ⟨hnorm B l r h hh hsmall hnL hnL', hpower B hB hsmall⟩)
  have Hq := mul_le_mul_of_nonneg_left hq' (show 0 ≤ C' * v ^ 4 by positivity)
  have he : C' * v ^ 4 * (2 * scaleR μ s t) = 2 * C' * v ^ 4 * scaleR μ s t := by ring
  rw [he] at Hq
  change _ < |profileCostFree μ t ω x y - K| at hbad
  exact (HH.trans (add_le_add_right Hq _)).trans_lt hbad

end FPPCurvature
