/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RoundedCrossing
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The new rounded crossing within the original sample's compactness range. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A short crossing with equal heights up to rounding is inexpensive and satisfies both
the compactness height bound and the short-scale central motion bound. -/
theorem restore_crossing_with_compactness {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1) (ω : Config 1)
    {a c b y : ℤ} (hab : a < b) (hr : 0 < r)
    (hW : 1 ≤ scaleW μ r t) (hQ : 0 ≤ scaleR μ r t)
    {M B A Cr s δ : ℝ} (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hδ : 0 ≤ δ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hs₂ : s ≤ 2 * δ)
    (hLr : 0 ≤ (L : ℝ) / r) (hsδ : s + (L : ℝ) / r ≤ 2 * δ)
    (hMB : M + 1 ≤ B) (hCrB : Cr ≤ B)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let U := scaledU O r
    let Y := scaledY μ t O r
    let x := cutSite L a y
    let Q := scaleR μ r t
    let InSq := fun v : Vertex 1 => |U v| ≤ B ∧ |Y v| ≤ B
    |Y x| ≤ M → |U x| ≤ B → |U (cutSite L b 0)| ≤ B →
    ((b - a : ℤ) : ℝ) * L / r ≤ s →
    (∀ w : ℤ, |lineOffset t 0 (cutSite L b w - x)| ≤ 1 → |Y (cutSite L b w)| ≤ M + 1 →
      ∃ q : (latticeGraph 1).Walk x (cutSite L b w), IsLayeredWalk L a b q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Cr * s ^ (1 / 20 : ℝ) * Q) →
    (∀ (w : ℤ) (q : (latticeGraph 1).Walk x (cutSite L b w)), IsLayeredWalk L a b q →
      InSq x → InSq (cutSite L b w) →
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ B * Q →
      (∀ z ∈ q.support, |Y z| ≤ A) ∧
      (∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ s →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A * (s + (L : ℝ) / r) ^ (1 / 20 : ℝ))) →
    ∃ (w : ℤ) (q : (latticeGraph 1).Walk x (cutSite L b w)),
      IsLayeredWalk L a b q ∧
      kernelCost μ t ω q ≤ 2 * Cr * δ ^ (1 / 20 : ℝ) * Q ∧
      |Y (cutSite L b w) - Y x| ≤ 1 / (2 * scaleW μ r t) ∧
      (∀ z ∈ q.support, |Y z| ≤ A) ∧
      |Y (cutPoint L c q) - Y x| ≤ 2 * A * δ ^ (1 / 20 : ℝ) := by
  intro U Y x Q InSq hx hU₀ hU₁ hgap hcross hmotion
  have hB (w : ℤ) (q : (latticeGraph 1).Walk x (cutSite L b w))
      (hq : IsLayeredWalk L a b q) (hy : |Y (cutSite L b w)| ≤ M + 1)
      (hc : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Cr * s ^ (1 / 20 : ℝ) * Q) :=
    hmotion w q hq
      ⟨hU₀, hx.trans (by linarith only [hMB])⟩ ⟨hU₁, hy.trans hMB⟩
      (hc.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hCr (Real.rpow_le_one hs hs₁ (by norm_num)) |>.trans hCrB) hQ))
  obtain ⟨w, q, hq, hc, hround, _, hcent⟩ :=
    restore_rounded_crossing hL μ t r O ω (c := c) hab hr hW hx hgap hcross
      (fun w q hq hy hc => (hB w q hq hy hc).2)
  have hy : |Y (cutSite L b w)| ≤ M + 1 := by
    have hW' : 1 / (2 * scaleW μ r t) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith only [hW])
    have hh := abs_sub_le (Y (cutSite L b w)) (Y x) 0
    simp only [sub_zero] at hh
    linarith only [hh, hround, hW', hx]
  have h₂ : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hrate (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 2 * δ) :
      v ^ (1 / 20 : ℝ) ≤ 2 * δ ^ (1 / 20 : ℝ) :=
    (restore_short_error_rate hδ hv (by norm_num) hv').trans
      (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hδ _))
  refine ⟨w, q, hq, ?_, hround, (hB w q hq hy hc).1, ?_⟩
  · rw [sep_kernelCost_eq_reducedCost μ t ω q htangent]
    calc
      _ ≤ Cr * s ^ (1 / 20 : ℝ) * Q := hc
      _ ≤ Cr * (2 * δ ^ (1 / 20 : ℝ)) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrate s hs hs₂) hCr) hQ
      _ = _ := by ring
  · rw [mul_comm 2 A, mul_assoc A]
    exact hcent.trans (mul_le_mul_of_nonneg_left (hrate _ (add_nonneg hs hLr) hsδ) hA)

end FPPCurvature
