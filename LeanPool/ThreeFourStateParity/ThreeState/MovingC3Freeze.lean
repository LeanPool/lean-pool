/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Analytic

public import Mathlib.Analysis.Complex.Liouville

public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform analytic freezing at the actual parity point z=-1 -/

@[expose] public section

noncomputable section
open Matrix Filter Finset Set Metric
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedPhysical C153.ThreeStateC1 C153.FiniteSampleCH
open C153.RegularFastSlow C153.RegularTwoState

/-- The closed analytic disk centered at the parity point minus one. -/
def parityDisk (r : ℝ) : Set ℂ := closedBall (-1:ℂ) r

theorem parityQuarter_in_band {z : ℂ} (hz : z ∈ parityDisk (1 / 4)) : z ∈ band 2 := by
  have hdist : ‖z-(-1:ℂ)‖ ≤ 1/4 := by
    simpa only [parityDisk, mem_closedBall, dist_eq_norm] using hz
  have h₁ := norm_le_insert' z (-1:ℂ)
  rw [norm_neg, norm_one] at h₁
  have h₂ := norm_le_insert' (-1:ℂ) z
  rw [norm_neg (1:ℂ), norm_one, norm_sub_rev] at h₂
  have hLo : (1/2:ℝ) ≤ ‖z‖ := by linarith
  have hp : 0 < ‖z‖ := (by norm_num : (0:ℝ)<1/2).trans_le hLo
  refine ⟨norm_pos_iff.mp hp, by linarith, ?_⟩
  rw [norm_inv]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hLo
  simpa only [one_div, inv_inv, div_eq_inv_mul, mul_one] using h

theorem nested_parity_disks {x z : ℂ} (hx : x ∈ parityDisk (1 / 8))
    (hz : z ∈ closedBall x (1 / 8)) : z ∈ parityDisk (1/4) := by
  have h₁ : dist x (-1:ℂ) ≤ 1/8 := mem_closedBall.mp hx
  have h₂ : dist z x ≤ 1/8 := mem_closedBall.mp hz
  exact mem_closedBall.mpr ((dist_triangle z x (-1:ℂ)).trans (by linarith))

/-- A single Cauchy bound works for every analytic member of a uniformly
bounded family on the parity disk. -/
theorem parity_local_lipschitz (F : ℂ → ℂ) (B : ℝ)
    (ha : ∀ z ∈ parityDisk (1 / 4), AnalyticAt ℂ F z)
    (hb : ∀ z ∈ parityDisk (1 / 4), ‖F z‖ ≤ B)
    {z : ℂ} (hz : z ∈ parityDisk (1 / 8)) :
    ‖F z-F (-1)‖ ≤ (8*B)*‖z-(-1:ℂ)‖ := by
  have hdiff (x : ℂ) (hx : x ∈ parityDisk (1/8)) : DifferentiableAt ℂ F x :=
    (ha x (nested_parity_disks hx (mem_closedBall_self (by norm_num)))).differentiableAt
  have hder (x : ℂ) (hx : x ∈ parityDisk (1/8)) : ‖deriv F x‖ ≤ 8*B := by
    have hd : DiffContOnCl ℂ F (ball x (1/8)) := by
      constructor
      · intro w hw
        exact (ha w (nested_parity_disks hx
          (ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt
      · intro w hw
        have hcl : closure (ball x (1/8)) ⊆ closedBall x (1/8) :=
          closure_minimal ball_subset_closedBall isClosed_closedBall
        exact (ha w (nested_parity_disks hx (hcl hw))).continuousAt.continuousWithinAt
    have hSphere (w : ℂ) (hw : w ∈ sphere x (1/8)) : ‖F w‖ ≤ B :=
      hb w (nested_parity_disks hx (sphere_subset_closedBall hw))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ)<1/8) hd hSphere
    calc
      _ ≤ B/(1/8:ℝ) := h
      _ = _ := by ring
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder
    (convex_closedBall (-1:ℂ) (1/8)) (mem_closedBall_self (by norm_num)) hz

theorem analytic_family_freezes (F : ℕ → ℂ → ℂ) (B : ℝ) (z : ℕ → ℂ)
    (ha : ∀ᶠ k in atTop, ∀ w ∈ parityDisk (1 / 4), AnalyticAt ℂ (F k) w)
    (hb : ∀ᶠ k in atTop, ∀ w ∈ parityDisk (1 / 4), ‖F k w‖ ≤ B)
    (hz : Tendsto z atTop (𝓝 (-1))) :
    Tendsto (fun k => F k (z k)-F k (-1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hznear : ∀ᶠ k in atTop, z k ∈ parityDisk (1/8) :=
    ((Metric.tendsto_nhds.1 hz) _ (by norm_num)).mono fun _ hk => mem_closedBall.mpr hk.le
  have hn : Tendsto (fun k => (8*B)*‖z k-(-1:ℂ)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      tendsto_const_nhds.mul ((hz.sub (tendsto_const_nhds (x := (-1:ℂ)))).norm)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hn
  filter_upwards [ha,hb,hznear] with k hak hbk hzk
  exact parity_local_lipschitz (F k) B hak hbk hzk

theorem C6_remainder_freezes (m : ℕ → PhysicalThree) (K : ℝ) (z : ℕ → ℂ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hz : Tendsto z atTop (𝓝 (-1))) (i j : Fin 2) :
    Tendsto (fun k => C6Remainder (m k) (z k) i j-C6Remainder (m k) (-1) i j)
      atTop (𝓝 0) := by
  have hlarge := tendsto_atTop.1 hd₂ (2*(1+(2:ℝ))*K)
  apply analytic_family_freezes (fun k w => C6Remainder (m k) w i j) (Cbound K 2 0) z _ _ hz
  · filter_upwards [h,hlarge] with k hk hl w hw
    exact C6_remainder_analyticAt (m k) K 2 hk (by norm_num) hl w (parityQuarter_in_band hw) i j
  · filter_upwards [h,hlarge] with k hk hl w hw
    exact C6_all_remainders_bound (m k) K 2 hk (by norm_num) hl w (parityQuarter_in_band hw) i j

/-- The actual tilted generator entry divided by the largest parity diagonal magnitude. -/
def normalizedTilt (m : PhysicalThree) (z : ℂ) (i j : Fin 3) : ℂ :=
  m.tilted z i j / (d₁ m : ℂ)

theorem normalizedTilt_bound (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (z : ℂ) (hz : z ∈ band 2) (i j : Fin 3) :
    ‖normalizedTilt m z i j‖ ≤ 3 := by
  have h1 : 0 < d₁ m := h.positive₂.trans_le h.order12
  have hj : diagonalRate m j ≤ d₁ m := by
    fin_cases j
    · exact le_rfl
    · exact h.order12
    · exact h.order23.trans h.order12
  have hn := (tilted_column_bound m i j 2 (by norm_num) z hz).trans
    (mul_le_mul_of_nonneg_left hj (by norm_num))
  unfold normalizedTilt
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  exact (div_le_iff₀ h1).2 (by linarith)

theorem normalizedTilt_freezes (m : ℕ → PhysicalThree) (K : ℝ) (z : ℕ → ℂ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hz : Tendsto z atTop (𝓝 (-1))) (i j : Fin 3) :
    Tendsto (fun k => normalizedTilt (m k) (z k) i j-normalizedTilt (m k) (-1) i j)
      atTop (𝓝 0) := by
  apply analytic_family_freezes (fun k w => normalizedTilt (m k) w i j) 3 z _ _ hz
  · apply Eventually.of_forall
    intro k w hw
    simpa only [normalizedTilt, div_eq_mul_inv] using
      (tilted_entry_analyticAt (m k) (parityQuarter_in_band hw).1 i j).fun_mul
        (analyticAt_const (v := (d₁ (m k) : ℂ)⁻¹))
  · exact h.mono fun k hk w hw => normalizedTilt_bound (m k) K hk w (parityQuarter_in_band hw) i j

theorem moving_eventually_in_band {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 (-1))) :
    ∀ᶠ k in atTop, z k ∈ band 2 :=
  ((Metric.tendsto_nhds.1 hz) (1/4) (by norm_num)).mono fun _ hk =>
    parityQuarter_in_band (mem_closedBall.mpr hk.le)

theorem highModes_at_parity (m : PhysicalThree) : highModes m (-1) = 0 := by
  norm_num [highModes]

end C153.MovingC3
