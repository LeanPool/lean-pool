/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale comparisons uniform in the intrinsic chart parameters. -/

public section

namespace FPPLattice

open CurvatureVariance Filter Set
open scoped Topology

theorem intCell_scale_lower (μ : PtNorm 1) (K : ℝ) (hK : 1 ≤ K) :
    ∃ k : ℝ, 0 < k ∧ ∀ {n t q w : ℝ}, 1 ≤ n → |t| ≤ 1 → 0 < w →
      envelopeB μ (1 / 10) 1 n t ≤ K * q → n * secondDiff μ t (w / n) = q →
      k * n ^ (1 / 10 : ℝ) ≤ q ∧ k * q ≤ w := by
  obtain ⟨c, _, hc, _, henv⟩ := envelopeB_bounds μ
    (show 0 < (1 / 10 : ℝ) by norm_num) (by norm_num)
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  have hK₀ := zero_lt_one.trans_le hK
  let k := min (c / K) (1 / (1 + V))
  have hk : 0 < k := lt_min (div_pos hc hK₀) (by positivity)
  refine ⟨k, hk, ?_⟩
  intro n t q w hn ht hw hle heq
  have hn₀ := zero_lt_one.trans_le hn
  have henv' := (henv t (ht.trans (by norm_num)) 1 n le_rfl hn).1.trans hle
  have hq : (c / K) * n ^ (1 / 10 : ℝ) ≤ q := by
    calc
      _ = (c * n ^ (1 / 10 : ℝ)) / K := by ring
      _ ≤ q := (div_le_iff₀ hK₀).2 (by simpa only [one_pow, mul_one, mul_comm K q] using henv')
  have hqn : q ≤ V * w := by
    have hh := mul_le_mul_of_nonneg_left (secondDiff_le_mul_abs μ t (w / n)) hn₀.le
    rw [heq, abs_of_pos (div_pos hw hn₀)] at hh
    convert hh using 1
    change V * w = n * (V * (w / n))
    field_simp
  have hkV : k * V ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hV).trans ?_
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity : 0 < 1 + V)).2 (by linarith)
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hq, ?_⟩
  calc
    _ ≤ k * (V * w) := mul_le_mul_of_nonneg_left hqn hk.le
    _ = (k * V) * w := by ring
    _ ≤ w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hkV hw.le

theorem intCell_scale_upper (μ : PtNorm 1) (hS : StrictConvex ℝ {z : Pt 1 | μ.val z ≤ 1})
    (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ {n t q w : ℝ}, N ≤ n → |t| ≤ 1 → 0 < q → 0 < w →
      scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
      n * secondDiff μ t (w / n) = q → w ≤ min ε 1 * n ∧ w ≤ q ^ 2 := by
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨N, hN, hupper⟩ := envelopeB_le_mul_sqrt μ hS
    (show 0 < (1 / 10 : ℝ) by norm_num) (by norm_num) (div_pos (Real.sqrt_pos.2 hε') hK₀)
  refine ⟨N, hN, ?_⟩
  intro n t q w hn ht hq hw hR hle heq
  have hn₀ := zero_lt_one.trans_le (hN.trans hn)
  have h := (hupper n hn t (ht.trans (by norm_num))).2
  have hq' := hle.trans (mul_le_mul_of_nonneg_left h hK₀.le)
  rw [← mul_assoc, mul_div_cancel₀ _ hK₀.ne'] at hq'
  have hwq := (int_width_bounds μ hn₀ hw t hR heq).2.1.trans
    (int_width_bounds μ hn₀ hw t hR heq).2.2
  refine ⟨hwq.trans ((pow_le_pow_left₀ hq.le hq' 2).trans_eq ?_), hwq⟩
  rw [mul_pow, Real.sq_sqrt hε'.le, Real.sq_sqrt hn₀.le]

theorem intCell_scale_mesh_threshold (k θ : ℝ) (hk : 0 < k) (hθ : 0 < θ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n q w : ℝ}, M ≤ n → k * n ^ (1 / 10 : ℝ) ≤ q → k * q ≤ w →
      k ≤ q ∧ 1 ≤ θ * n ∧ 1 ≤ θ * w := by
  have hlim := (tendsto_rpow_atTop (show 0 < (1 / 10 : ℝ) by norm_num)).const_mul_atTop
    (show 0 < θ * k * k by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (1 : ℝ))
  refine ⟨max 1 (max N θ⁻¹), le_max_left _ _, ?_⟩
  intro n q w hn hq hw
  have hn₁ := (le_max_left 1 (max N θ⁻¹)).trans hn
  have hn' := (le_max_right 1 (max N θ⁻¹)).trans hn
  refine ⟨(le_mul_of_one_le_right hk.le (Real.one_le_rpow hn₁ (by norm_num))).trans hq, ?_, ?_⟩
  · rw [← mul_inv_cancel₀ hθ.ne']
    exact mul_le_mul_of_nonneg_left ((le_max_right N θ⁻¹).trans hn') hθ.le
  · calc
      1 ≤ θ * k * k * n ^ (1 / 10 : ℝ) := hN n ((le_max_left N θ⁻¹).trans hn')
      _ = θ * (k * (k * n ^ (1 / 10 : ℝ))) := by ring
      _ ≤ θ * w := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq hk.le).trans hw) hθ.le

end FPPLattice
