/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Thresholds at consecutive lengths

An integer version of the lower spacing condition suffices. For each
fixed exponent c between zero and one, all sufficiently large lengths
simultaneously have the required drop for every admissible next length.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Chowla.Ladder

/-- Third iterated logarithm of the interval length. -/
def triple (H : ℕ) : ℝ := Real.log (Real.log (Real.log (H : ℝ)))

/-- The threshold δ(H), with κ = c/100. -/
def threshold (c : ℝ) (H : ℕ) : ℝ := triple H ^ (-(c / 100))

theorem triple_tendsto : Tendsto triple atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem threshold_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (threshold c) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : 0 < c / 100)).comp triple_tendsto

theorem threshold_z (c : ℝ) {H : ℕ} (ht : 0 < triple H) :
    z (threshold c H) = triple H ^ c := by
  rw [z, threshold, Real.rpow_neg ht.le, one_div, inv_inv,
    ← Real.rpow_mul_natCast ht.le]
  congr 1
  norm_num

/-- A lower bound on the fourth logarithm of the next length. -/
theorem fourth_lower {H ℓ : ℕ} (hH : 0 < H) (hl : H ≤ (2 * ℓ) ^ 15)
    (h₁ : 120 ≤ Real.log (H : ℝ))
    (h₂ : 60 ≤ Real.log (Real.log (H : ℝ))) (h₃ : 2 ≤ triple H) :
    0 < triple (2 ^ ℓ * H) ∧ triple H / 2 ≤ Real.log (triple (2 ^ ℓ * H)) := by
  have hℓ : 0 < ℓ := by
    by_contra! he
    have hz : ℓ = 0 := by omega
    simp [hz] at hl
    omega
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    linarith
  have hnew : (ℓ : ℝ) / 2 ≤ Real.log (↑(2 ^ ℓ * H) : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ℓ)]
  have hq : Real.log (H : ℝ) ≤ 15 * Real.log (2 * (ℓ : ℝ)) := by
    have hs : (H : ℝ) ≤ (2 * (ℓ : ℝ)) ^ 15 := by exact_mod_cast hl
    have := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at this
    simpa using this
  have h₄ : Real.log (H : ℝ) / 30 ≤ Real.log (Real.log (↑(2 ^ ℓ * H) : ℝ)) := by
    have hs := Real.log_le_log (by positivity) hnew
    have he : Real.log ((ℓ : ℝ) / 2) = Real.log (2 * (ℓ : ℝ)) - Real.log 4 := by
      rw [show (ℓ : ℝ) / 2 = 2 * ℓ / (4 : ℝ) by ring, Real.log_div (by positivity) (by norm_num)]
    rw [he] at hs
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
  have h₅ : Real.log (Real.log (H : ℝ)) / 2 ≤ triple (2 ^ ℓ * H) := by
    have hs := Real.log_le_log (by linarith) h₄
    rw [Real.log_div (by linarith) (by norm_num)] at hs
    unfold triple
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 30)]
  refine ⟨by linarith, ?_⟩
  have hs := Real.log_le_log (by linarith) h₅
  rw [Real.log_div (by linarith) (by norm_num)] at hs
  change triple H - Real.log 2 ≤ _ at hs
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem threshold_spacing {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, H ≤ (2 * ℓ) ^ 15 →
      threshold c (2 ^ ℓ * H) ≤ goal (threshold c H) := by
  have hsmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hc')).comp triple_tendsto).eventually
    (gt_mem_nhds (by positivity : 0 < c / 100))
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 120,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 60,
    triple_tendsto.eventually_ge_atTop 2, hsmall] with H hH h₁ h₂ h₃ h₄
  intro ℓ hℓ
  obtain ⟨ht, hb⟩ := fourth_lower hH hℓ h₁ h₂ h₃
  have hp : 0 < triple H := by linarith
  change triple H ^ (-(1 - c)) < c / 100 at h₄
  have hz : triple H ^ c ≤ c / 100 * triple H := by
    calc
      _ = triple H ^ (-(1 - c)) * triple H := by
        rw [← Real.rpow_add_one hp.ne']
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄.le hp.le
  rw [goal, threshold_z c hp, threshold, Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

/-- The single threshold for every iteration, independent of the
number of subsequent steps. -/
structure Ready (c : ℝ) (H : ℕ) : Prop where
  small : Small (threshold c H)
  next : ∀ ℓ : ℕ, H ≤ (2 * ℓ) ^ 15 → threshold c (2 ^ ℓ * H) ≤ goal (threshold c H)

theorem always_ready {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready c H := by
  filter_upwards [threshold_spacing hc hc', triple_tendsto.eventually_gt_atTop 0,
    (threshold_tendsto hc).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))]
      with H hn ht hs
  exact ⟨⟨Real.rpow_pos_of_pos ht _, hs.le⟩, hn⟩

theorem Ready.half {c : ℝ} {H ℓ : ℕ} (D : Ready c H) (hl : H ≤ (2 * ℓ) ^ 15) :
    threshold c (2 ^ ℓ * H) ≤ threshold c H / 2 := by
  have h := D.next ℓ hl
  linarith [Small.goal_le_loss (threshold c H), D.small.loss_small, D.small.pos]

end Chowla.Ladder
