/-
Copyright (c) 2026 Ben Cassie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Cassie
-/
/-
MIT License

Copyright (c) 2026 Ben Cassie

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.Kuramoto.DiscreteConvergence

/-!
Two-node convergence under a stricter step bound. The general discrete
convergence theorem starts at three nodes. Here the two-node gap follows a
scalar recurrence and contracts when `hK ≤ 1/2` for unit coupling.
-/

@[expose] public section

namespace Kuramoto

open Real

theorem two_node_diameter_eq_abs (θ : Fin 2 → ℝ) :
    diameter θ = |θ 1 - θ 0| := by
  rcases le_total (θ 0) (θ 1) with h | h
  · have hmax : phaseMax θ = θ 1 := le_antisymm
      (Finset.sup'_le _ _ (fun i _ => by fin_cases i <;> simp [h]))
      (Finset.le_sup' θ (Finset.mem_univ 1))
    have hmin : phaseMin θ = θ 0 := le_antisymm
      (Finset.inf'_le θ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ (fun i _ => by fin_cases i <;> simp [h]))
    rw [diameter, hmax, hmin, abs_of_nonneg (sub_nonneg.mpr h)]
  · have hmax : phaseMax θ = θ 0 := le_antisymm
      (Finset.sup'_le _ _ (fun i _ => by fin_cases i <;> simp [h]))
      (Finset.le_sup' θ (Finset.mem_univ 0))
    have hmin : phaseMin θ = θ 1 := le_antisymm
      (Finset.inf'_le θ (Finset.mem_univ 1))
      (Finset.le_inf' _ _ (fun i _ => by fin_cases i <;> simp [h]))
    rw [diameter, hmax, hmin, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem two_node_step_gap (K h : ℝ) (θ : Fin 2 → ℝ) :
    discreteStep K h 2 (fun _ _ => 1) θ 1 -
      discreteStep K h 2 (fun _ _ => 1) θ 0 =
      (θ 1 - θ 0) - 2 * h * K * sin (θ 1 - θ 0) := by
  have hsin : sin (θ 0 - θ 1) = -sin (θ 1 - θ 0) := by
    rw [show θ 0 - θ 1 = -(θ 1 - θ 0) by ring, Real.sin_neg]
  simp only [discreteStep, weightedKuramotoF, Fin.sum_univ_two, one_mul, sub_self, sin_zero,
    zero_add, add_zero]
  rw [hsin]
  ring

theorem two_node_gap_nonneg (a D : ℝ) (ha : 0 ≤ a) (ha_le : a ≤ 1 / 2)
    (hD : 0 ≤ D) : 0 ≤ D - 2 * a * sin D := by
  have hs := Real.sin_le hD
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith) hD]

theorem two_node_gap_contract (a D D₀ : ℝ) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hD0 : 0 < D₀) (hpi : D₀ < π) (hbound : D ≤ D₀) :
    D - 2 * a * sin D ≤ (1 - 2 * a * sinc D₀) * D := by
  have hsinc : sinc D₀ ≤ sinc D := sinc_lower hD0 hpi hD hbound
  have hsin : sinc D * D = sin D := sinc_mul_self D
  nlinarith [mul_nonneg ha (mul_nonneg hD (sub_nonneg.mpr hsinc))]

theorem two_node_step_diam_eq (K h : ℝ) (ha : 0 ≤ h * K)
    (ha_le : h * K ≤ 1 / 2) (θ : Fin 2 → ℝ) :
    diameter (discreteStep K h 2 (fun _ _ => 1) θ) =
      diameter θ - 2 * (h * K) * sin (diameter θ) := by
  rw [two_node_diameter_eq_abs, two_node_diameter_eq_abs,
    two_node_step_gap]
  rcases le_total (θ 0) (θ 1) with h01 | h10
  · have hD : 0 ≤ θ 1 - θ 0 := sub_nonneg.mpr h01
    rw [abs_of_nonneg hD]
    have hn := two_node_gap_nonneg (h * K) (θ 1 - θ 0) ha ha_le hD
    have heq : θ 1 - θ 0 - 2 * h * K * sin (θ 1 - θ 0) =
        (θ 1 - θ 0) - 2 * (h * K) * sin (θ 1 - θ 0) := by ring
    rw [heq, abs_of_nonneg hn]
  · have hD : 0 ≤ θ 0 - θ 1 := sub_nonneg.mpr h10
    rw [abs_of_nonpos (sub_nonpos.mpr h10)]
    have hn := two_node_gap_nonneg (h * K) (θ 0 - θ 1) ha ha_le hD
    have hsin : sin (θ 1 - θ 0) = -sin (θ 0 - θ 1) := by
      rw [show θ 1 - θ 0 = -(θ 0 - θ 1) by ring, Real.sin_neg]
    rw [hsin]
    have heq : θ 1 - θ 0 - 2 * h * K * -sin (θ 0 - θ 1) =
        -((θ 0 - θ 1) - 2 * (h * K) * sin (θ 0 - θ 1)) := by ring
    rw [heq, abs_neg, abs_of_nonneg hn]
    rw [show -(θ 1 - θ 0) = θ 0 - θ 1 by ring]

theorem two_node_step_diam_contract (K h : ℝ) (ha : 0 ≤ h * K)
    (ha_le : h * K ≤ 1 / 2) (θ : Fin 2 → ℝ)
    (D₀ : ℝ) (hD0 : 0 < D₀) (hpi : D₀ < π)
    (hbound : diameter θ ≤ D₀) :
    diameter (discreteStep K h 2 (fun _ _ => 1) θ) ≤
      (1 - 2 * (h * K) * sinc D₀) * diameter θ := by
  rw [two_node_step_diam_eq K h ha ha_le θ]
  exact two_node_gap_contract (h * K) (diameter θ) D₀ ha
    (diameter_nonneg θ) hD0 hpi hbound

/-- Two unit-coupled nodes converge when the step is at most half the row budget. -/
theorem two_node_flow_tendsto_zero (K h : ℝ) (hK : 0 < K) (hh : 0 < h)
    (ha_le : h * K ≤ 1 / 2) (θ₀ : Fin 2 → ℝ)
    (hpi : diameter θ₀ < π) :
    Filter.Tendsto
      (fun k => diameter (discreteFlow K h 2 (fun _ _ => 1) θ₀ k))
      Filter.atTop (nhds 0) := by
  have ha : 0 ≤ h * K := (mul_pos hh hK).le
  have hstep : ∀ i, h * K * rowSum 2 (fun _ _ => 1) i ≤ 1 := by
    intro i
    rw [rowSum_ones_two]
    nlinarith
  let κ := 1 - 2 * (h * K) * sinc (diameter θ₀)
  refine discreteFlow_tendsto_zero_of_contract K h (fun _ _ => 1) θ₀ κ
    (discreteFlow_bounded_skew K h hK.le hh.le (fun _ _ => 1)
      (fun _ _ _ => zero_le_one) θ₀ hpi hstep) ?_ ?_
  · intro hpos
    have hsinc_pos : 0 < sinc (diameter θ₀) := Real.sinc_pos (by rwa [abs_of_pos hpos])
    have hsinc_le : sinc (diameter θ₀) ≤ 1 := Real.sinc_le_one _
    constructor
    · have hm := mul_le_mul_of_nonneg_left hsinc_le (show 0 ≤ 2 * (h * K) by positivity)
      dsimp [κ]
      nlinarith
    · dsimp [κ]
      nlinarith [mul_pos (show 0 < 2 * (h * K) by positivity) hsinc_pos]
  · intro hpos θ hbound
    exact two_node_step_diam_contract K h ha ha_le θ (diameter θ₀) hpos hpi hbound

end Kuramoto
