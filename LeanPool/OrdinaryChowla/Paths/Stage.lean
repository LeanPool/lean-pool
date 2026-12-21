/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Choices
public import LeanPool.OrdinaryChowla.Paths.Scale

/-! # Quantitative choices for one lift

The same estimates apply for the scalar cutoff and for the smaller
central cutoff. All constants below are independent of the input graph.
-/

@[expose] public section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C c d J N σ a t b α θ w e D : ℝ}

/-- Parameter bounds for the strong and weak stages of the path argument. -/
structure StageParams (N t D σ α θ w e : ℝ) : Prop where
  small : 24 * σ ≤ t ^ 3
  large : 8 ≤ t ^ 3 * N
  start : w ≤ σ
  strong : w ≤ θ
  fraction : θ ≤ 1
  major : spectralError N ≤ e
  loss : (2 + 20 * (2 / D) ^ 6) * e ≤ stageLoss N

/-- The first two entries pay for the initial and strong cluster thresholds.
The third pays for the propagation over six weak steps. -/
def stageCapacity (C d σ : ℝ) :=
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  min σ (min (α * (beta C d σ / 2) / 3000) (α * D ^ 6 / 1000000))

theorem bound_stageCapacity (hA : 0 < A) (hC : 0 < C) :
    PowerBound A 29 1557 (stageCapacity C) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hα := (((bound_side A 29 hC).div h2).pow 3).div (show (0 : ℝ) < 4 by norm_num)
  have hb := (bound_beta hA 29 hC).div h2
  have hD := (bound_floorDeg hA 29 hC).div h2
  have hθ := (hα.mul hb).div (show (0 : ℝ) < 3000 by norm_num)
  have hlast := (hα.mul (hD.pow 6)).div (show (0 : ℝ) < 1000000 by norm_num)
  exact ((PowerBound.sigma hA 29).weaken (by decide : 29 ≤ 1557)).min
    ((hθ.weaken (by decide)).min hlast)

theorem stage_loss_bound (hN : 1 ≤ N) (hd : 0 < D) (hd1 : D ≤ 1) (hp : 0 < α)
    (hcap : stageLoss N ≤ α * D ^ 6 / 1000000) :
    (2 + 20 * (2 / D) ^ 6) * (600 * N ^ (-(1 : ℝ) / 10000) / α) ≤ stageLoss N := by
  have hN' := zero_lt_one.trans_le hN
  have hs : 0 < stageLoss N := by unfold stageLoss; positivity
  have hw : N ^ (-(1 : ℝ) / 10000) = stageLoss N * stageLoss N := by
    unfold stageLoss
    rw [← Real.rpow_add hN']
    norm_num
  rw [hw]
  have h1 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 ≤ 1000000 := by
    linarith [pow_le_one₀ hd.le hd1 (n := 6)]
  have h2 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 * stageLoss N ≤ α * D ^ 6 := by
    linarith [mul_le_mul_of_nonneg_right h1 hs.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 hs.le]

theorem beta_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 0 ≤ σ) (hs1 : σ ≤ 1) : beta C d σ ≤ 1 := by
  have hk := kappa_pos (zero_lt_one.trans_le hc) hd
  have hk1 := kappa_le_one hc hd hd1
  have hsq := pow_le_one₀ hs hs1 (n := 2)
  have hp := (mul_le_of_le_one_right hk.le hsq).trans hk1
  have h1 : pairThreshold (kappa C d) σ ≤ 1 := by unfold pairThreshold; linarith
  have h2 : 0 ≤ pairThreshold (kappa C d) σ := by unfold pairThreshold; positivity
  have h3 := (mul_le_of_le_one_right (mul_nonneg hk.le h2) hsq).trans
    ((mul_le_of_le_one_right hk.le h1).trans hk1)
  have h4 : kappa C d * pairThreshold (kappa C d) σ * σ ^ 2 / 8 ≤ 1 := by linarith
  unfold beta pathThreshold
  linarith [pow_le_one₀ (by positivity) h4 (n := 2)]

theorem stage_small (hc : 1 ≤ C) (hpos : 0 < c) (hc₁ : 192 * c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have hs := side_pos (zero_lt_one.trans_le hc) hd
  have h1 : side C d ^ 4 ≤ side C d ^ 3 :=
    pow_le_pow_of_le_one hs.le (side_le_one hc hd hd1) (by decide)
  have h2 : testCut C c d J ≤ c * side C d ^ 3 :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hpos.le)
  linarith [mul_le_mul_of_nonneg_right hc₁ (pow_nonneg hs.le 3)]

theorem stage_of_capacity (hN : 1 ≤ N) (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hsmall : 24 * σ ≤ (side C d / 2) ^ 3) (hcap : stageLoss N ≤ stageCapacity C d σ) :
    let t := side C d / 2
    let D := floorDeg C d σ / 2
    let α := t ^ 3 / 4
    let θ := α * (beta C d σ / 2) / 3000
    let w := N ^ (-(1 : ℝ) / 10000)
    StageParams N t D σ α θ w (600 * w / α) := by
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  let θ := α * (beta C d σ / 2) / 3000
  let w := N ^ (-(1 : ℝ) / 10000)
  have hN' := zero_lt_one.trans_le hN
  have hC := zero_lt_one.trans_le hc
  have hT : 0 < t := half_pos (side_pos hC hd)
  have ht1 : t ≤ 1 := by unfold t; linarith [side_le_one hc hd hd1]
  have ht3 := pow_le_one₀ hT.le ht1 (n := 3)
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α ≤ 1 := by unfold α; linarith
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ stageLoss N :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hw₂ : N⁻¹ ≤ w := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  simp only [stageCapacity, le_min_iff] at hcap
  obtain ⟨ha, hb, hc'⟩ := hcap
  have hs : 0 < σ := hw.trans_le (hw₁.trans ha)
  change 24 * σ ≤ t ^ 3 at hsmall
  have hs1 : σ ≤ 1 := by linarith
  have hβ := beta_le_one hc hd hd1 hs.le hs1
  have hθ : θ ≤ α / 3000 := by
    unfold θ
    linarith [mul_le_of_le_one_right hα.le (by linarith : beta C d σ / 2 ≤ 1)]
  have hD : 0 < D := half_pos (floorDeg_pos hC hd hs)
  have hD1 : D ≤ 1 := by
    have hle : floorDeg C d σ ≤ side C d := min_le_left _ _
    unfold D
    linarith [side_le_one hc hd hd1]
  refine ⟨hsmall, ?_, hw₁.trans ha, hw₁.trans hb, ?_, ?_, stage_loss_bound hN hD hD1 hα hc'⟩
  · have h₁ := hw₂.trans ((hw₁.trans hb).trans hθ)
    rw [← one_div, div_le_iff₀ hN'] at h₁
    change 8 ≤ t ^ 3 * N
    unfold α at h₁
    linarith
  · change θ ≤ 1
    linarith
  · have h₁ : spectralError N ≤ w :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    refine h₁.trans ((le_div_iff₀ hα).mpr ?_)
    change w * α ≤ 600 * w
    linarith [mul_le_of_le_one_right hw.le hα1]

/-- Quantitative geometric stage for either endpoint-size threshold. -/
theorem eventually_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192 * c ≤ 1)
    (ha : a * 1557 < 1 / 20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1 + J) * d ≤ 1 → N ^ (-a) ≤ 8 * d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1 : ℝ) / 10000)
      StageParams N t D σ α θ w (600 * w / α) := by
  have hC := zero_lt_one.trans_le hc
  obtain ⟨A, hA, h⟩ := testCut_range hC hp
  have ha' : a * ((1557 : ℕ) : ℝ) < 1 / 20000 := by norm_num; exact ha
  filter_upwards [eventually_ge_atTop 1, (bound_stageCapacity hA hC).absorb ha'] with N hN hcap
  intro d J hd hd1 hj hj' hdens
  exact stage_of_capacity hN hc hd hd1 (stage_small hc hp hc₁ hd hd1 hj)
    (by simpa only [stageLoss, neg_div] using hcap d _ (h d J hd hd1 hj hj') hdens)

end Chowla.Paths
