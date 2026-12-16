/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable

/-! # Gate box bounds and strip containment -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem gate_xi_continuous (p : Pt 1) (θ : ℝ) : Continuous (xi p θ) := by
  have ht : Continuous trv := Infra.Slab.continuous_tr_apply 0
  exact ((Pt.continuous_lon.sub continuous_const).mul_const _).add
    ((ht.sub continuous_const).mul_const _)

private theorem gate_eta_continuous (p : Pt 1) (θ : ℝ) : Continuous (eta p θ) := by
  have ht : Continuous trv := Infra.Slab.continuous_tr_apply 0
  exact ((ht.sub continuous_const).mul_const _).sub
    ((Pt.continuous_lon.sub continuous_const).mul_const _)

private theorem gateRect_isClosed (p : Pt 1) (θ σ K P ℓ H : ℝ) :
    IsClosed (gateRect p θ σ K P ℓ H) :=
  (isClosed_le continuous_const (gate_xi_continuous p θ)).inter
    ((isClosed_le (gate_xi_continuous p θ) continuous_const).inter
      (isClosed_le ((gate_eta_continuous p θ).sub continuous_const).abs continuous_const))

theorem gate_abs_center_le {σ K w : ℝ} (hσ : σ ∈ ({-1, 1} : Finset ℝ))
    (hK : 0 ≤ K) (hw : 0 ≤ w) : |σ * K * w| = K * w := by
  have h : σ = -1 ∨ σ = 1 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hσ
  rw [abs_mul, abs_mul, abs_of_nonneg hK, abs_of_nonneg hw]
  rcases h with rfl | rfl <;> simp

theorem gateBox_coordinate_bounds {p z : Pt 1} {θ σ K P ℓ H : ℝ}
    (hz : z ∈ gateBox p θ σ K P ℓ H) (hσ : σ ∈ ({-1, 1} : Finset ℝ))
    (hK : 0 ≤ K) :
    P * ℓ - 2 ≤ xi p θ z ∧ xi p θ z ≤ (P + 1) * ℓ + 2 ∧
      |eta p θ z| ≤ (K + 1) * Real.sqrt (ℓ * H) + 2 := by
  rw [gateBox, (gateRect_isClosed p θ σ K P ℓ H).cthickening_eq_biUnion_closedBall
    (by norm_num)] at hz
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz
  change dist z q ≤ 2 at hzq
  change P * ℓ ≤ xi p θ q ∧ xi p θ q ≤ (P + 1) * ℓ ∧
    |eta p θ q - σ * K * Real.sqrt (ℓ * H)| ≤ Real.sqrt (ℓ * H) at hq
  have hs := dist_sq_eq_xi_eta p θ z q
  have hx : |xi p θ z - xi p θ q| ≤ dist z q := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
    rw [sq_abs, hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he : |eta p θ z - eta p θ q| ≤ dist z q := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
    rw [sq_abs, hs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hqη := (abs_sub_le (eta p θ q) (σ * K * Real.sqrt (ℓ * H)) 0).trans
    (add_le_add_left hq.2.2 _)
  rw [sub_zero, sub_zero, gate_abs_center_le hσ hK (Real.sqrt_nonneg _)] at hqη
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hq.1, (abs_le.mp (hx.trans hzq)).1]
  · linarith only [hq.2.1, (abs_le.mp (hx.trans hzq)).2]
  · have hh := abs_sub_le (eta p θ z) (eta p θ q) 0
    rw [sub_zero, sub_zero] at hh
    linarith only [hh, he, hzq, hqη]

theorem gate_dist_le_abs_add_abs (p : Pt 1) (θ : ℝ) (x : Pt 1) :
    dist x p ≤ |xi p θ x| + |eta p θ x| := by
  apply (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    two_ne_zero).mp
  rw [dist_sq_eq_xi_eta p θ, xi_self, eta_self, sub_zero, sub_zero]
  have hmul := mul_nonneg (abs_nonneg (xi p θ x)) (abs_nonneg (eta p θ x))
  nlinarith only [hmul, sq_abs (xi p θ x), sq_abs (eta p θ x)]

theorem gate_mem_strip_of_dist {n : ℝ} {p x : Pt 1}
    (h₁ : dist x p ≤ Pt.lon p) (h₂ : dist x p ≤ n - Pt.lon p) : x ∈ strip n := by
  have hx := abs_le.mp (gate_abs_lon_sub_le_dist x p)
  exact ⟨by linarith only [hx.1, h₁], by linarith only [hx.2, h₂]⟩

theorem gate_scales_of_small {ε h H ℓ : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hh : 1 ≤ h) (hhH : h ≤ ε * H) (hHℓ : H ≤ ε * ℓ) :
    0 < H ∧ 0 < ℓ ∧ 2 ≤ H ∧ H ≤ ℓ ∧ 2 ≤ Real.sqrt (ℓ * H) := by
  have hH : 0 < H := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hh.trans hhH)) hε.le
  have hℓ : 0 < ℓ := pos_of_mul_pos_right (hH.trans_le hHℓ) hε.le
  have hH₂ : 2 ≤ H := by nlinarith only [hh, hhH, mul_le_mul_of_nonneg_right hε₂ hH.le]
  have hHle : H ≤ ℓ := hHℓ.trans (mul_le_of_le_one_left hℓ.le (by linarith))
  refine ⟨hH, hℓ, hH₂, hHle, ?_⟩
  rw [← Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num)]
  have hm : (2 : ℝ) * 2 ≤ ℓ * H := mul_le_mul (hH₂.trans hHle) hH₂ (by norm_num) hℓ.le
  exact Real.sqrt_le_sqrt (by simpa only [pow_two] using hm)

theorem gate_box_in_profile_region {p z : Pt 1} {θ σ K P ℓ H : ℝ}
    (hz : z ∈ gateBox p θ σ K P ℓ H) (hσ : σ ∈ ({-1, 1} : Finset ℝ))
    (hK : 2 ≤ K) (hP : 20 ≤ P) (hℓ : 2 ≤ ℓ) (hw : 2 ≤ Real.sqrt (ℓ * H)) :
    |xi p θ z| ≤ (P + 10) * ℓ ∧ |eta p θ z| ≤ 2 * K * Real.sqrt (ℓ * H) := by
  obtain ⟨hx₀, hx₁, he⟩ := gateBox_coordinate_bounds hz hσ (by linarith)
  have hpℓ : 20 * 2 ≤ P * ℓ := mul_le_mul hP hℓ (by norm_num) (by linarith)
  have hpos : 0 ≤ xi p θ z := by linarith only [hx₀, hpℓ]
  rw [abs_of_nonneg hpos]
  refine ⟨by linarith only [hx₁, hℓ], he.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (ℓ * H))
  linarith only [hw, hm]

end FPPFluctuations.Gate
