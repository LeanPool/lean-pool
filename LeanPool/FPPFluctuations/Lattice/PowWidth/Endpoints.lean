/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoints and uniform size of the derivative windows

For `power.tex`, lines 574–586, the inverse images of the two derivative levels
are the endpoints of the window. Hölder continuity bounds their separation
from below, while the strict derivative gaps on compact sets give uniform
shrinkage.
-/

public section

namespace FPPLattice

open CurvatureVariance Set Filter
open scoped Topology

private theorem pow_quarter_rpow_pow_four {d : ℝ} (hd : 0 ≤ d) :
    (d ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
  norm_num

private theorem pow_continuous_of_quarter_holder {g : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hh : ∀ s t : ℝ, |g s - g t| ≤ H * |s - t| ^ (1 / 4 : ℝ)) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(ε / H) ^ (4 : ℕ), pow_pos (div_pos hε hH) _, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have heq : ((ε / H) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = ε / H := by
    rw [← Real.rpow_natCast (ε / H), ← Real.rpow_mul (div_nonneg hε.le hH.le)]
    norm_num
  have hlt := Real.rpow_lt_rpow (abs_nonneg _) hy (by norm_num : (0 : ℝ) < 1 / 4)
  rw [heq] at hlt
  exact (hh y x).trans_lt ((mul_lt_mul_of_pos_left hlt hH).trans_eq
    (by rw [mul_div_cancel₀ _ hH.ne']))

private theorem pow_eventually_exp_neg_lt {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ l : ℝ, B ≤ l → Real.exp (-l) < d :=
  eventually_atTop.1 (Real.tendsto_exp_neg_atTop_nhds_zero (Iio_mem_nhds hd))

/-- If the two derivative levels are in the chart image, the window is exactly the interval
between their inverse images. -/
theorem pow_derivativeWindow_eq_Icc (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hm : StrictMono (deriv (slopeCost μ))) {a b : ℝ}
    (ha : a ∈ Icc (-2 : ℝ) 2) (hb : b ∈ Icc (-2 : ℝ) 2)
    (hda : deriv (slopeCost μ) a = deriv (slopeCost μ) t - Real.exp (-l))
    (hdb : deriv (slopeCost μ) b = deriv (slopeCost μ) t + Real.exp (-l)) :
    powDerivativeWindow μ t l = Icc a b := by
  ext s
  change (s ∈ Icc (-2 : ℝ) 2 ∧
    |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ Real.exp (-l)) ↔ a ≤ s ∧ s ≤ b
  rw [abs_le]
  constructor
  · rintro ⟨_, hlo, hhi⟩
    exact ⟨hm.le_iff_le.mp (by linarith only [hda, hlo]),
      hm.le_iff_le.mp (by linarith only [hdb, hhi])⟩
  · rintro ⟨hlo, hhi⟩
    have h₁ := hm.monotone hlo
    have h₂ := hm.monotone hhi
    exact ⟨⟨ha.1.trans hlo, hhi.trans hb.2⟩, by linarith only [hda, h₁],
      by linarith only [hdb, h₂]⟩

private theorem pow_exists_chart_endpoints {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) :
    ∃ B : ℝ, ∀ l : ℝ, B ≤ l → ∀ t : Icc (-1 : ℝ) 1,
      ∃ a b : ℝ, a ∈ Icc (- (3 / 2) : ℝ) (3 / 2) ∧ b ∈ Icc (- (3 / 2) : ℝ) (3 / 2) ∧
        g a = g t - Real.exp (-l) ∧ g b = g t + Real.exp (-l) := by
  let d := min (g (-1) - g (-(3 / 2))) (g (3 / 2) - g 1)
  have hd : 0 < d := lt_min (sub_pos.mpr (hm (by norm_num))) (sub_pos.mpr (hm (by norm_num)))
  obtain ⟨B, hB⟩ := pow_eventually_exp_neg_lt hd
  refine ⟨B, fun l hl t => ?_⟩
  have hleft := (hB l hl).trans_le (min_le_left _ _)
  have hright := (hB l hl).trans_le (min_le_right _ _)
  have hmin := hm.monotone t.property.1
  have hmax := hm.monotone t.property.2
  have he := Real.exp_pos (-l)
  have hab : (-(3 / 2) : ℝ) ≤ 3 / 2 := by norm_num
  have hivt := intermediate_value_Icc hab hg.continuousOn
  obtain ⟨a, ha, hda⟩ := hivt (show g t - Real.exp (-l) ∈ Icc (g (-(3 / 2))) (g (3 / 2)) from
    ⟨by linarith only [hleft, hmin], by linarith only [hright, hmax, he]⟩)
  obtain ⟨b, hb, hdb⟩ := hivt (show g t + Real.exp (-l) ∈ Icc (g (-(3 / 2))) (g (3 / 2)) from
    ⟨by linarith only [hleft, hmin, he], by linarith only [hright, hmax]⟩)
  exact ⟨a, b, ha, hb, hda, hdb⟩

private theorem pow_minimal_chart_gap {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc (-2 : ℝ) 2, d ≤ g (x + ε) - g x := by
  have hc : Continuous (fun x => g (x + ε) - g x) :=
    (hg.comp (continuous_id.add continuous_const)).sub hg
  have hn : (Icc (-2 : ℝ) 2).Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  exact ⟨g (x + ε) - g x, sub_pos.mpr (hm (lt_add_of_pos_right x hε)), fun _ hy => hx hy⟩

theorem pow_width_endpoints (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 :
IsC1HolderOnCircle μ (1 / 4)) :
    ∃ l₀ c : ℝ, 1 ≤ l₀ ∧ 0 < c ∧
      (∀ l : ℝ, l₀ ≤ l → ∀ t : Set.Icc (-1 : ℝ) 1,
        let a := sInf (powDerivativeWindow μ t l)
        let b := sSup (powDerivativeWindow μ t l)
        |a| ≤ 3 / 2 ∧ |b| ≤ 3 / 2 ∧
        deriv (slopeCost μ) a = deriv (slopeCost μ) t - Real.exp (-l) ∧
        deriv (slopeCost μ) b = deriv (slopeCost μ) t + Real.exp (-l) ∧
        c * Real.exp (-4 * l) ≤ powWidth μ t l) ∧
      (∀ ε : ℝ, 0 < ε → ∃ l₁ : ℝ, l₀ ≤ l₁ ∧ ∀ l : ℝ, l₁ ≤ l →
        ∀ t : Set.Icc (-1 : ℝ) 1, powWidth μ t l ≤ ε) := by
  obtain ⟨hd, H, hH, hholder⟩ := pow_slopeCost_deriv_holder μ hC1
  have hm := pow_slopeCost_deriv_strictMono μ hS hd
  have hg := pow_continuous_of_quarter_holder hH hholder
  obtain ⟨B, hB⟩ := pow_exists_chart_endpoints hg hm
  let L := max 1 B
  have hends (l : ℝ) (hl : L ≤ l) (t : Icc (-1 : ℝ) 1) :
      ∃ a b : ℝ, a ∈ Icc (- (3 / 2) : ℝ) (3 / 2) ∧ b ∈ Icc (- (3 / 2) : ℝ) (3 / 2) ∧
        a ≤ b ∧ powDerivativeWindow μ t l = Icc a b ∧
        deriv (slopeCost μ) a = deriv (slopeCost μ) t - Real.exp (-l) ∧
        deriv (slopeCost μ) b = deriv (slopeCost μ) t + Real.exp (-l) := by
    obtain ⟨a, b, ha, hb, hda, hdb⟩ := hB l ((le_max_right _ _).trans hl) t
    have hsub : Icc (- (3 / 2) : ℝ) (3 / 2) ⊆ Icc (-2 : ℝ) 2 :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    have hab : a ≤ b := hm.le_iff_le.mp (by
      rw [hda, hdb]
      linarith only [Real.exp_pos (-l)])
    exact ⟨a, b, ha, hb, hab, pow_derivativeWindow_eq_Icc μ t l hm (hsub ha) (hsub hb) hda hdb,
      hda, hdb⟩
  refine ⟨L, (2 / H) ^ (4 : ℕ), le_max_left _ _, pow_pos (div_pos (by norm_num) hH) _, ?_, ?_⟩
  · intro l hl t
    obtain ⟨a, b, ha, hb, hab, hw, hda, hdb⟩ := hends l hl t
    dsimp only
    rw [powWidth, hw, csInf_Icc hab, csSup_Icc hab]
    refine ⟨abs_le.mpr ha, abs_le.mpr hb, hda, hdb, ?_⟩
    have h := hholder b a
    have hdiff : deriv (slopeCost μ) b - deriv (slopeCost μ) a = 2 * Real.exp (-l) := by
      rw [hda, hdb]
      ring
    rw [hdiff, abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hr : (2 / H) * Real.exp (-l) ≤ (b - a) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hH, mul_comm _ H]
      exact h
    have hpow := pow_le_pow_left₀ (by positivity) hr 4
    rwa [mul_pow, pow_quarter_rpow_pow_four (sub_nonneg.mpr hab), ← Real.exp_natCast_mul,
      show (4 : ℕ) * (-l) = -4 * l by push_cast; ring] at hpow
  · intro ε hε
    obtain ⟨d, hdpos, hd⟩ := pow_minimal_chart_gap hg hm hε
    obtain ⟨M, hM⟩ := pow_eventually_exp_neg_lt (half_pos hdpos)
    refine ⟨max L M, le_max_left _ _, fun l hl t => ?_⟩
    obtain ⟨a, b, ha, _, hab, hw, hda, hdb⟩ := hends l ((le_max_left _ _).trans hl) t
    rw [powWidth, hw, csInf_Icc hab, csSup_Icc hab]
    by_contra! hwide
    have hgap := hd a ((Icc_subset_Icc (by norm_num) (by norm_num) :
      Icc (- (3 / 2) : ℝ) (3 / 2) ⊆ Icc (-2 : ℝ) 2) ha)
    have hbound := hm.monotone (show a + ε ≤ b by linarith only [hwide])
    have he := hM l ((le_max_right _ _).trans hl)
    linarith only [hgap, hbound, he, hda, hdb]

end FPPLattice
