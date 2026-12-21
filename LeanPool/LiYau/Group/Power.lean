/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Endpoint

/-! # From two-sided volume power laws at the identity to all-scale doubling -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsIsometricSMul X X] [ProperSpace X] {r R c d : ℝ}
open Kernel

/-- Two-sided power bounds on ball volumes along the given filter of radii. -/
def PowerVolume (μ : Measure X) (l : Filter ℝ) (d : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r in l,
    a * r ^ d ≤ μ.real (ball (1 : X) r) ∧ μ.real (ball (1 : X) r) ≤ b * r ^ d

private theorem double_of_real (hc : 0 ≤ c)
    (e : μ.real (ball (1 : X) (2 * r)) ≤ c * μ.real (ball 1 r)) (x : X) :
    μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r) := by
  rw [group_ball μ x,group_ball μ x]
  apply (ENNReal.toReal_le_toReal measure_ball_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).mp
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]

private theorem double_of_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : 0 < r)
    (u : a * r ^ d ≤ μ.real (ball (1 : X) r)) (v : μ.real (ball (1 : X) (2 * r)) ≤
      b * (2 * r) ^ d) (x : X) :
    μ (ball x (2 * r)) ≤ ENNReal.ofReal (b * 2 ^ d / a) * μ (ball x r) := by
  apply double_of_real (by positivity)
  rw [Real.mul_rpow (by norm_num) p.le] at v
  refine v.trans ?_
  calc
    _ = b * 2 ^ d / a * (a * r ^ d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left u (by positivity)

theorem PowerVolume.small (h : PowerVolume μ (𝓝[>] (0 : ℝ)) d) :
    ∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨s,p,q⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨s/4,div_pos p (by norm_num),max 1 (b * 2 ^ d / a),le_max_left _ _,fun x r i j => ?_⟩
  exact (double_of_power ha hb i (q ⟨i,by linarith⟩).1
    (q ⟨by positivity,by linarith⟩).2 x).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem PowerVolume.large (h : PowerVolume μ atTop d) (hR : 0 < R)
    (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) :
    ∃ C ≥ 1, ∀ r > 0, VolumeBound μ r C := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨s,q⟩ := eventually_atTop.1 e
  let M := μ.real (ball (1 : X) (2*s)) / μ.real (ball 1 R)
  refine ⟨max c (max M (b * 2 ^ d / a)),hc.trans (le_max_left _ _),fun _ _ x r i _ => ?_⟩
  by_cases j : r ≤ R
  · exact (Dbl x r i j).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  by_cases k : s ≤ r
  · exact (double_of_power ha hb i (q _ k).1 (q _ (by linarith : s ≤ 2*r)).2 x).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) _)
  have u : 0 < μ.real (ball (1 : X) R) :=
    ENNReal.toReal_pos (measure_ball_pos μ 1 hR).ne' measure_ball_lt_top.ne
  have l : 0 ≤ M := by unfold M; positivity
  refine (double_of_real l ?_ x).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) _)
  have y : μ.real (ball (1 : X) R) ≤ μ.real (ball 1 r) :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball (le_of_not_ge j)))
  apply le_trans _ (mul_le_mul_of_nonneg_left y l)
  unfold M
  rw [div_mul_cancel₀ _ u.ne']
  exact ENNReal.toReal_mono measure_ball_lt_top.ne
    (measure_mono (ball_subset_ball (by linarith)))

end
end LiYau.FormData.IsDirichlet
