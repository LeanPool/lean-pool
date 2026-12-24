/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Kernels.TextBridges.Wt1TowerKit
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Matan Calc

Kepler.Nli.Core.MatanCalc — Pure Mathlib real-analysis lemmas for `matan`, `matanD`, `matanDD`
on `(-1, ∞)`, extracted cleanly with ZERO `QInterval` / `TaylorSecond` / `TaylorCert` imports.

Provides:
- `lkB_hasDerivAt_artanh`: `HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x` on `(-1, 1)`
- `lkB_matan_neg_eq`: `matan (-(u ^ 2)) = Real.artanh u / u` for `0 < u < 1`
- `lkB_matan_zero`: `matan 0 = 1`
- `lkB_matanDD_continuousAt_zero`: `ContinuousAt matanDD 0`
- `lkB_matanDD_antitoneOn`: `AntitoneOn matanDD (Set.Ioi (-1))`
- `lkB_matanDD_pos`: `0 < matanDD t` for `-1 < t`
- `lkB_matanD_strictMonoOn`: `StrictMonoOn matanD (Set.Ioi (-1))`
- `lkB_matanD_monotoneOn`: `MonotoneOn matanD (Set.Ioi (-1))`

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.Nli.Core

open Kepler.Text
open Kepler.NliBanks12
open Filter
open scoped Topology

/-! ## 1. `artanh` derivative and negative-branch `matan` identity -/

/-- `HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x` on `(-1, 1)`. -/
theorem lkB_hasDerivAt_artanh {x : ℝ} (h1 : x < 1) (hm1 : -1 < x) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have hd := nb12_hasDerivAt_artanh (ne_of_lt h1) (ne_of_gt hm1)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hm1 h1] with u hu
  show Real.artanh u = Real.log ((1 + u) / (1 - u)) / 2
  exact (Real.artanh_eq_half_log
    (Set.mem_Icc.mpr ⟨hu.1.le, hu.2.le⟩)).trans (by ring)

/-- Negative-branch identity: for `0 < u < 1`, `matan (-(u ^ 2)) = Real.artanh u / u`. -/
theorem lkB_matan_neg_eq {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    matan (-(u ^ 2)) = Real.artanh u / u := by
  unfold matan
  have hne : -(u ^ 2) ≠ 0 := by linarith [sq_pos_of_pos h0]
  have hng : ¬(-(u ^ 2) > 0) := by linarith [sq_nonneg u]
  simp only [hne, hng, ↓reduceIte]
  rw [show -(-(u ^ 2)) = u ^ 2 from by ring]
  rw [show Real.sqrt (u ^ 2) = u from Real.sqrt_sq h0.le]
  have hum : u ∈ Set.Icc (-1) 1 := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  rw [Real.artanh_eq_half_log hum]
  field_simp

/-- Value at zero: `matan 0 = 1`. -/
theorem lkB_matan_zero : matan 0 = 1 := by
  simp [matan]

/-! ## 2. Derivative, continuity at `0`, and antitonicity of `matanDD` on `(-1, ∞)` -/

theorem lkB_matanDD_hasDerivAt {t : ℝ} (ht1 : -1 < t) (ht0 : t ≠ 0) :
    HasDerivAt matanDD
      (15 * (1 / (1 + t) - matan t) / (8 * t ^ 3) +
        5 / (4 * t ^ 2 * (1 + t) ^ 2) + 1 / (t * (1 + t) ^ 3)) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have h3over : HasDerivAt (fun u : ℝ => 3 / (2 * u)) (-(3 / (2 * t ^ 2))) t := by
    have h := (hasDerivAt_const t (3 : ℝ)).div
      ((hasDerivAt_id t).const_mul 2) (mul_ne_zero two_ne_zero ht0)
    exact h.congr_deriv (by simp only [id_eq]; field_simp [ht0]; ring)
  have hcoef : HasDerivAt (fun u : ℝ => -(3 / (2 * u))) (3 / (2 * t ^ 2)) t :=
    h3over.neg.congr_deriv (by ring)
  have hbase : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hsq : HasDerivAt (fun u : ℝ => (1 + u) ^ 2) (2 * (1 + t)) t :=
    (hbase.pow 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ => 2 * u * (1 + u) ^ 2)
      (2 * (1 + t) ^ 2 + 2 * t * (2 * (1 + t))) t :=
    (((hasDerivAt_id t).const_mul 2).mul hsq).congr_deriv (by simp only [id_eq]; ring)
  have hposinv : HasDerivAt (fun u : ℝ => 1 / (2 * u * (1 + u) ^ 2))
      (-1 / (2 * t ^ 2 * (1 + t) ^ 2) - 1 / (t * (1 + t) ^ 3)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div hden
      (mul_ne_zero (mul_ne_zero two_ne_zero ht0) (pow_ne_zero 2 h1t))
    exact h.congr_deriv (by field_simp [ht0, h1t]; ring)
  have hform : HasDerivAt
      (fun u : ℝ => -(3 / (2 * u)) * matanD u - 1 / (2 * u * (1 + u) ^ 2))
      (15 * (1 / (1 + t) - matan t) / (8 * t ^ 3) +
        5 / (4 * t ^ 2 * (1 + t) ^ 2) + 1 / (t * (1 + t) ^ 3)) t := by
    have h := hcoef.mul (matanD_hasDerivAt ht1) |>.sub hposinv
    refine h.congr_deriv ?_
    rw [matanD_of_ne ht0, matanDD_of_ne ht0]
    field_simp [ht0, h1t]
    ring
  refine hform.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ u in 𝓝 t, u ≠ 0 := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t)
        (by linarith : t < t / 2)] with u hu
      exact ne_of_lt (by linarith [hu.2])
    · filter_upwards [Ioo_mem_nhds (by linarith : t / 2 < t)
        (by linarith : t < t + 1)] with u hu
      exact ne_of_gt (by linarith [hu.1])
  filter_upwards [hev] with u hu
  exact matanDD_eq_matanD_of_ne hu

theorem lkB_matan_le_rat_neg {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0) :
    matan t < (15 + 40 * t + 33 * t ^ 2) / (15 * (1 + t) ^ 3) := by
  have hpos : (0 : ℝ) < -t := by linarith
  have hu2 : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hpos.le
  have hs0 : (0 : ℝ) < Real.sqrt (-t) := Real.sqrt_pos.mpr hpos
  have hs1 : Real.sqrt (-t) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    linarith
  have harg : t = -(Real.sqrt (-t) ^ 2) := by rw [hu2]; ring
  have hmeq : matan t = Real.artanh (Real.sqrt (-t)) / Real.sqrt (-t) := by
    conv_lhs => rw [harg]
    exact lkB_matan_neg_eq hs0 hs1
  have hlog : Real.artanh (Real.sqrt (-t)) =
      Real.log ((1 + Real.sqrt (-t)) / (1 - Real.sqrt (-t))) / 2 := by
    rw [Real.artanh_eq_half_log
      (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)]
    ring
  have hden : (1 : ℝ) - Real.sqrt (-t) ^ 2 = 1 + t := by rw [hu2]; ring
  have hs3 : Real.sqrt (-t) ^ 3 = Real.sqrt (-t) * (-t) := by
    calc Real.sqrt (-t) ^ 3 = Real.sqrt (-t) * Real.sqrt (-t) ^ 2 := by ring
      _ = Real.sqrt (-t) * (-t) := by rw [hu2]
  have hs5 : Real.sqrt (-t) ^ 5 = Real.sqrt (-t) * t ^ 2 := by
    calc Real.sqrt (-t) ^ 5 = Real.sqrt (-t) * (Real.sqrt (-t) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (-t) * (-t) ^ 2 := by rw [hu2]
      _ = Real.sqrt (-t) * t ^ 2 := by ring
  have hs7 : Real.sqrt (-t) ^ 7 = -(Real.sqrt (-t) * t ^ 3) := by
    calc Real.sqrt (-t) ^ 7 = Real.sqrt (-t) * (Real.sqrt (-t) ^ 2) ^ 3 := by ring
      _ = Real.sqrt (-t) * (-t) ^ 3 := by rw [hu2]
      _ = -(Real.sqrt (-t) * t ^ 3) := by ring
  have hU : Real.artanh (Real.sqrt (-t)) / Real.sqrt (-t)
      ≤ 1 + (-t) / 3 + (-t) ^ 2 / 5 + (-t) ^ 3 / (7 * (1 + t)) := by
    rw [hlog, div_le_iff₀ hs0]
    refine le_trans (nb12w_artanh_le_sub7 hs0.le hs1) (le_of_eq ?_)
    rw [hden, hs3, hs5, hs7]
    field_simp
  have hkey : 1 + (-t) / 3 + (-t) ^ 2 / 5 + (-t) ^ 3 / (7 * (1 + t))
      < (15 + 40 * t + 33 * t ^ 2) / (15 * (1 + t) ^ 3) := by
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have heq : (15 + 40 * t + 33 * t ^ 2) / (15 * (1 + t) ^ 3)
        - (1 + (-t) / 3 + (-t) ^ 2 / 5 + (-t) ^ 3 / (7 * (1 + t)))
        = (-t) ^ 3 * (16 / 35 + 2 * (-t) / 105 + 2 * (-t) ^ 2 / 35) / (1 + t) ^ 3 := by
      field_simp
      ring
    have hposr : (0 : ℝ) <
        (-t) ^ 3 * (16 / 35 + 2 * (-t) / 105 + 2 * (-t) ^ 2 / 35) / (1 + t) ^ 3 := by
      positivity
    linarith
  rw [hmeq]
  exact lt_of_le_of_lt hU hkey

theorem lkB_matanDD_deriv_neg_of_neg {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0) :
    deriv matanDD t < 0 := by
  rw [(lkB_matanDD_hasDerivAt ht1 (ne_of_lt ht0)).deriv]
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hcomb : 15 * (1 / (1 + t) - matan t) / (8 * t ^ 3) +
      5 / (4 * t ^ 2 * (1 + t) ^ 2) + 1 / (t * (1 + t) ^ 3)
      = (15 + 40 * t + 33 * t ^ 2 - 15 * (1 + t) ^ 3 * matan t)
        / (8 * t ^ 3 * (1 + t) ^ 3) := by
    field_simp
    ring
  rw [hcomb]
  have hle := lkB_matan_le_rat_neg ht1 ht0
  have hN : (0 : ℝ) < 15 + 40 * t + 33 * t ^ 2 - 15 * (1 + t) ^ 3 * matan t := by
    have h1tp : (0 : ℝ) < 1 + t := by linarith
    have hmul : 15 * (1 + t) ^ 3 * matan t
        < 15 * (1 + t) ^ 3 * ((15 + 40 * t + 33 * t ^ 2) / (15 * (1 + t) ^ 3)) :=
      mul_lt_mul_of_pos_left hle (by positivity)
    have hcancel : 15 * (1 + t) ^ 3 * ((15 + 40 * t + 33 * t ^ 2) / (15 * (1 + t) ^ 3))
        = 15 + 40 * t + 33 * t ^ 2 := by
      field_simp
    linarith [hmul, hcancel]
  have hD : 8 * t ^ 3 * (1 + t) ^ 3 < 0 := by
    have h3 : t ^ 3 < 0 := by
      have ht3 : t ^ 3 = t * t ^ 2 := by ring
      rw [ht3]
      exact mul_neg_of_neg_of_pos ht0 (sq_pos_of_neg ht0)
    have h8 : 8 * t ^ 3 < 0 := by nlinarith [h3]
    have h1tp : (0 : ℝ) < 1 + t := by linarith
    have h1p : (0 : ℝ) < (1 + t) ^ 3 := by positivity
    exact mul_neg_of_neg_of_pos h8 h1p
  exact div_neg_of_pos_of_neg hN hD

theorem lkB_matanDD_strictAntiOn_neg : StrictAntiOn matanDD (Set.Ioo (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 0) ?_ ?_
  · intro x hx
    exact (lkB_matanDD_hasDerivAt hx.1 (ne_of_lt hx.2)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact lkB_matanDD_deriv_neg_of_neg hx.1 hx.2

theorem lkB_matanDD_tendsto_zero :
    Tendsto matanDD (𝓝[≠] (0 : ℝ)) (𝓝 (2 / 5)) := by
  have hEm : matanDD =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => -((3 : ℝ) / (4 * t ^ 2)) * (1 / (1 + t) - matan t)
        - 1 / (2 * t * (1 + t) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact matanDD_of_ne ht
  refine Tendsto.congr' hEm.symm ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < 1 / 4 := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
    have h := Metric.mem_ball.mp ht
    simpa [Real.dist_eq, sub_zero] using h
  have hSplit : (fun t : ℝ => -((3 : ℝ) / (4 * t ^ 2)) * (1 / (1 + t) - matan t)
        - 1 / (2 * t * (1 + t) ^ 2)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => (2 / 5 + t / 20 + 3 * t ^ 2 / 20) / (1 + t) ^ 2
        + (3 / (4 * t ^ 2)) * (matan t - (1 - t / 3 + t ^ 2 / 5))) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht htab
    have ht0 : t ≠ 0 := by simpa using ht
    have h1t : (1 : ℝ) + t ≠ 0 := by
      intro hh
      have ht1 : |t| = 1 := by
        have : t = -1 := by linarith
        rw [this]
        norm_num
      linarith
    field_simp
    ring
  refine Tendsto.congr' hSplit.symm ?_
  have hF : Tendsto (fun t : ℝ => (2 / 5 + t / 20 + 3 * t ^ 2 / 20) / (1 + t) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 / 5)) := by
    have hcont : ContinuousAt
        (fun t : ℝ => (2 / 5 + t / 20 + 3 * t ^ 2 / 20) / (1 + t) ^ 2) 0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (by fun_prop : ContinuousAt (fun t : ℝ => 2 / 5 + t / 20 + 3 * t ^ 2 / 20) 0)
      · exact (by fun_prop : ContinuousAt (fun t : ℝ => (1 + t) ^ 2) 0)
      · norm_num
    have h0 : (2 / 5 + (0 : ℝ) / 20 + 3 * (0 : ℝ) ^ 2 / 20) / (1 + 0) ^ 2 = 2 / 5 := by
      norm_num
    have h := hcont.tendsto
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have herr : Tendsto
      (fun t : ℝ => (3 / (4 * t ^ 2)) * (matan t - (1 - t / 3 + t ^ 2 / 5)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        ‖(3 / (4 * t ^ 2)) * (matan t - (1 - t / 3 + t ^ 2 / 5))‖ ≤ |t| / 7 := by
      filter_upwards [self_mem_nhdsWithin, hsmall] with t ht htab
      have ht0 : t ≠ 0 := by simpa using ht
      have ht2p : (0 : ℝ) < t ^ 2 := by
        rcases lt_or_gt_of_ne ht0 with h | h <;> nlinarith
      obtain ⟨h1, h2⟩ := abs_lt.mp htab
      have hbr := nb12w_matan_bracket3 h1.le h2.le
      have h3 : |(3 : ℝ) / (4 * t ^ 2)| = 3 / (4 * t ^ 2) := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * t ^ 2))]
      rw [Real.norm_eq_abs, abs_mul, h3]
      have hstep : (3 : ℝ) / (4 * t ^ 2) * |matan t - (1 - t / 3 + t ^ 2 / 5)|
          ≤ 3 / (4 * t ^ 2) * (4 * |t| ^ 3 / 21) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
      have hval : (3 : ℝ) / (4 * t ^ 2) * (4 * |t| ^ 3 / 21) = |t| / 7 := by
        have hcube : |t| ^ 3 = |t| * t ^ 2 := by
          rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, sq_abs t]
          ring
        rw [hcube]
        field_simp
        ring
      linarith [hstep, hval]
    have hlim : Tendsto (fun t : ℝ => |t| / 7) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => |t| / 7 := by fun_prop
      have h := hcont.tendsto (0 : ℝ)
      have h0 : |(0 : ℝ)| / 7 = 0 := by norm_num
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  have hsum := Tendsto.add hF herr
  simpa using hsum

theorem lkB_matanDD_continuousAt_zero : ContinuousAt matanDD 0 := by
  rw [Metric.continuousAt_iff, matanDD_zero]
  intro ε hε
  have hp : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), dist (matanDD t) (2 / 5) < ε :=
    (Metric.tendsto_nhds.mp lkB_matanDD_tendsto_zero) ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [matanDD_zero]
    simpa using hε
  · exact hsub ⟨by simpa [Real.dist_eq, sub_zero] using hx, hx0⟩

theorem lkB_matanDD_zero_le_of_neg {x : ℝ} (hx1 : -1 < x) (hx0 : x < 0) :
    matanDD 0 ≤ matanDD x := by
  have hleft : Tendsto matanDD (𝓝[<] (0 : ℝ)) (𝓝 (2 / 5)) :=
    lkB_matanDD_tendsto_zero.mono_left (nhdsWithin_mono 0 (fun z hz => ne_of_lt hz))
  have hA : ∀ᶠ z : ℝ in 𝓝[<] (0 : ℝ), matanDD z ≤ matanDD x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hx0)]
      with z hz0 hzx
    have hzx' : x < z := hzx
    have hz0' : z < 0 := hz0
    exact (lkB_matanDD_strictAntiOn_neg.antitoneOn
      (Set.mem_Ioo.mpr ⟨hx1, hx0⟩) (Set.mem_Ioo.mpr ⟨by linarith, hz0'⟩) hzx'.le)
  have h := le_of_tendsto hleft hA
  rw [matanDD_zero]
  exact h

theorem lkB_matanDD_le_zero_of_pos {y : ℝ} (hy0 : 0 < y) :
    matanDD y ≤ matanDD 0 := by
  have hright : Tendsto matanDD (𝓝[>] (0 : ℝ)) (𝓝 (2 / 5)) :=
    lkB_matanDD_tendsto_zero.mono_left (nhdsWithin_mono 0 (fun z hz => ne_of_gt hz))
  have hA : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), matanDD y ≤ matanDD z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy0)]
      with z hz0 hzy
    have hz0' : 0 < z := hz0
    have hzy' : z < y := hzy
    exact (matanDD_strictAntiOn_pos.antitoneOn
      (Set.mem_Ioi.mpr hz0') (Set.mem_Ioi.mpr hy0) hzy'.le)
  have h := ge_of_tendsto hright hA
  rw [matanDD_zero]
  exact h

theorem lkB_matanDD_antitoneOn : AntitoneOn matanDD (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rcases lt_trichotomy y 0 with hyneg | heqy | hypos
  · rcases lt_or_eq_of_le hxy with hlt | heq
    · exact (lkB_matanDD_strictAntiOn_neg.antitoneOn
        (Set.mem_Ioo.mpr ⟨hx, lt_trans hlt hyneg⟩)
        (Set.mem_Ioo.mpr ⟨by linarith, hyneg⟩) hlt.le)
    · exact le_of_eq (by rw [heq])
  · rw [heqy]
    rcases lt_or_eq_of_le hxy with hlt | heq
    · have hlt0 : x < 0 := by rw [heqy] at hlt; exact hlt
      exact lkB_matanDD_zero_le_of_neg hx hlt0
    · exact le_of_eq (by rw [heq, heqy])
  · rcases lt_trichotomy x 0 with hxneg | heqx | hxpos
    · exact le_trans (lkB_matanDD_le_zero_of_pos hypos)
        (lkB_matanDD_zero_le_of_neg hx hxneg)
    · rw [heqx]
      exact lkB_matanDD_le_zero_of_pos hypos
    · exact (matanDD_strictAntiOn_pos.antitoneOn (Set.mem_Ioi.mpr hxpos)
        (Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos hxy)) hxy)

/-! ## 3. Positivity of `matanDD` and monotonicity of `matanD` on `(-1, ∞)` -/

theorem lkB_arctan_gt_matanDD_bound {s : ℝ} (hs : 0 < s) :
    s * (3 + 5 * s ^ 2) / (3 * (1 + s ^ 2) ^ 2) < Real.arctan s := by
  have hcont : ContinuousOn
      (fun x : ℝ => Real.arctan x - x * (3 + 5 * x ^ 2) / (3 * (1 + x ^ 2) ^ 2))
      (Set.Ici 0) := by
    refine Real.continuous_arctan.continuousOn.sub ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (by fun_prop : Continuous (fun x : ℝ => x * (3 + 5 * x ^ 2))).continuousOn
    · exact (by fun_prop : Continuous (fun x : ℝ => 3 * (1 + x ^ 2) ^ 2)).continuousOn
    · intro x _
      exact ne_of_gt (by positivity : (0 : ℝ) < 3 * (1 + x ^ 2) ^ 2)
  have h := strictMonoOn_of_deriv_pos (D := Set.Ici (0 : ℝ))
    (f := fun x : ℝ => Real.arctan x - x * (3 + 5 * x ^ 2) / (3 * (1 + x ^ 2) ^ 2))
    (convex_Ici 0) hcont (fun x hx => by
      have hx0 : (0 : ℝ) < x := by simpa [interior_Ici, Set.mem_Ioi] using hx
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa [pow_one, mul_comm] using hasDerivAt_pow 2 x
      have hp : HasDerivAt (fun y : ℝ => 3 + 5 * y ^ 2) (10 * x) x :=
        ((hasDerivAt_const x (3 : ℝ)).add (h2.const_mul 5)).congr_deriv (by ring)
      have hnum : HasDerivAt (fun y : ℝ => y * (3 + 5 * y ^ 2))
          ((3 + 5 * x ^ 2) + x * (10 * x)) x :=
        ((hasDerivAt_id x).mul hp).congr_deriv (by simp only [id_eq]; ring)
      have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).add h2).congr_deriv (by ring)
      have hden : HasDerivAt (fun y : ℝ => 3 * (1 + y ^ 2) ^ 2)
          (12 * x * (1 + x ^ 2)) x :=
        ((hbase.pow 2).const_mul 3).congr_deriv (by ring)
      have hquot : HasDerivAt
          (fun y : ℝ => y * (3 + 5 * y ^ 2) / (3 * (1 + y ^ 2) ^ 2))
          ((((3 + 5 * x ^ 2) + x * (10 * x)) * (3 * (1 + x ^ 2) ^ 2) -
            x * (3 + 5 * x ^ 2) * (12 * x * (1 + x ^ 2))) /
            (3 * (1 + x ^ 2) ^ 2) ^ 2) x :=
        hnum.div hden (by positivity)
      have hderiv := (Real.hasDerivAt_arctan x).sub hquot
      have hfun : ((Real.arctan : ℝ → ℝ) -
          (fun y : ℝ => y * (3 + 5 * y ^ 2) / (3 * (1 + y ^ 2) ^ 2))) =
          (fun y : ℝ => Real.arctan y - y * (3 + 5 * y ^ 2) / (3 * (1 + y ^ 2) ^ 2)) := by
        funext y; rfl
      rw [hfun] at hderiv
      rw [hderiv.deriv]
      have hEq : 1 / (1 + x ^ 2) -
          ((((3 + 5 * x ^ 2) + x * (10 * x)) * (3 * (1 + x ^ 2) ^ 2) -
            x * (3 + 5 * x ^ 2) * (12 * x * (1 + x ^ 2))) /
            (3 * (1 + x ^ 2) ^ 2) ^ 2) =
          8 * x ^ 4 / (3 * (1 + x ^ 2) ^ 3) := by
        field_simp
        ring
      rw [hEq]
      positivity)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  simpa using h

theorem lkB_matanDD_pos {t : ℝ} (ht : -1 < t) : 0 < matanDD t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have hge := lkB_matanDD_zero_le_of_neg ht h
    rw [matanDD_zero] at hge
    linarith
  · subst h
    rw [matanDD_zero]
    norm_num
  · have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr h
    have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt h.le
    have hb := lkB_arctan_gt_matanDD_bound hs
    have hm : matan t = Real.arctan (Real.sqrt t) / Real.sqrt t := by
      unfold matan
      simp only [ne_of_gt h, h, ↓reduceIte]
    have hstep : 3 * (1 + t) ^ 2 * matan t - (3 + 5 * t) > 0 := by
      rw [hm]
      have hpos3 : (0 : ℝ) < 3 * (1 + Real.sqrt t ^ 2) ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left hb hpos3
      have hcancel : 3 * (1 + Real.sqrt t ^ 2) ^ 2 *
          (Real.sqrt t * (3 + 5 * Real.sqrt t ^ 2) /
            (3 * (1 + Real.sqrt t ^ 2) ^ 2)) =
          Real.sqrt t * (3 + 5 * Real.sqrt t ^ 2) := by
        field_simp
      rw [hcancel, hs2, mul_comm (Real.sqrt t) (3 + 5 * t)] at hmul
      have hkey : 3 + 5 * t <
          3 * (1 + t) ^ 2 * Real.arctan (Real.sqrt t) / Real.sqrt t :=
        (lt_div_iff₀ hs).mpr hmul
      have hshape : 3 * (1 + t) ^ 2 * (Real.arctan (Real.sqrt t) / Real.sqrt t) =
          3 * (1 + t) ^ 2 * Real.arctan (Real.sqrt t) / Real.sqrt t := by
        ring
      rw [hshape]
      linarith
    have hform : matanDD t = (3 * (1 + t) ^ 2 * matan t - (3 + 5 * t)) /
        (4 * t ^ 2 * (1 + t) ^ 2) := by
      rw [matanDD_of_ne (ne_of_gt h)]
      have ht0 : t ≠ 0 := ne_of_gt h
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith
      field_simp
      ring
    rw [hform]
    exact div_pos hstep (by positivity)

theorem lkB_matanD_strictMonoOn : StrictMonoOn matanD (Set.Ioi (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-1)) ?_ ?_
  · intro x hx
    rw [Set.mem_Ioi] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact matanD_hasDerivAt_zero.continuousAt.continuousWithinAt
    · exact (matanD_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(matanD_hasDerivAt hx).deriv]
    exact lkB_matanDD_pos hx

theorem lkB_matanD_monotoneOn : MonotoneOn matanD (Set.Ioi (-1)) :=
  lkB_matanD_strictMonoOn.monotoneOn

end Kepler.Nli.Core
