/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounded records of the rescaled length envelope

The deterministic start of the removal of the shorter-length supremum in
`intrinsic.tex`, lines 545–561. The interval of real lengths over which one
record determines the envelope eventually contains every fixed dilation of
the rounded record length.
-/

public section

open CurvatureVariance Filter Set
open scoped Topology

namespace FPPLattice

private theorem int_record_scaleR_continuousOn (μ : PtNorm 1) (t : ℝ) :
    ContinuousOn (fun s => scaleR μ s t) (Ioi 0) := by
  intro r hr
  have hr₀ : 0 < r := hr
  have hR := (scaleR_spec μ hr₀ t).1
  let f : ℝ → ℝ := fun x => Real.sqrt (x / r) * scaleR μ r t
  have hf : Continuous f :=
    (Real.continuous_sqrt.comp (continuous_id.div_const r)).mul continuous_const
  have hfr : f r = scaleR μ r t := by simp [f, hr₀.ne']
  have hlo : Tendsto (fun x => min (scaleR μ r t) (f x)) (𝓝[Ioi 0] r)
      (𝓝 (scaleR μ r t)) := by
    simpa only [ContinuousWithinAt, hfr, min_self] using
      ((continuous_const (y := scaleR μ r t)).min hf).continuousWithinAt (s := Ioi 0) (x := r)
  have hhi : Tendsto (fun x => max (scaleR μ r t) (f x)) (𝓝[Ioi 0] r)
      (𝓝 (scaleR μ r t)) := by
    simpa only [ContinuousWithinAt, hfr, max_self] using
      ((continuous_const (y := scaleR μ r t)).max hf).continuousWithinAt (s := Ioi 0) (x := r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx₀ : 0 < x := hx
    rcases le_total r x with h | h
    · exact (min_le_left ..).trans (scaleR_mono μ hr₀ h t)
    · apply (min_le_right ..).trans
      have hscale := scaleR_le_sqrt_mul μ hx₀ h t
      have hmul := mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg (x / r))
      rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hx₀.le hr₀.le),
        show x / r * (r / x) = 1 by field_simp [hx₀.ne', hr₀.ne'],
        Real.sqrt_one, one_mul] at hmul
      exact hmul
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases le_total r x with h | h
    · exact (scaleR_le_sqrt_mul μ hr₀ h t).trans (le_max_right ..)
    · exact (scaleR_mono μ (show 0 < x from hx) h t).trans (le_max_left ..)

private theorem int_record_weight (μ : PtNorm 1) {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (t : ℝ) :
    (r / x) ^ (1 / 10 : ℝ) * scaleRA μ 1 x t =
      r ^ (1 / 10 : ℝ) * (scaleR μ x t / x ^ (1 / 10 : ℝ)) := by
  rw [scaleRA_one, Real.div_rpow hr.le hx.le, div_mul_eq_mul_div, mul_div_assoc]

private theorem int_record_exists (μ : PtNorm 1) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    ∃ m ∈ Icc 1 s, ∀ r : ℝ, m ≤ r → r ≤ s →
      envelopeB μ (1 / 10) 1 r t = (r / m) ^ (1 / 10 : ℝ) * scaleR μ m t := by
  have hI : Icc 1 s ⊆ Ioi (0 : ℝ) := fun _ hx => zero_lt_one.trans_le hx.1
  have hcont : ContinuousOn (fun x => scaleR μ x t / x ^ (1 / 10 : ℝ)) (Icc 1 s) :=
    ((int_record_scaleR_continuousOn μ t).mono hI).div
      (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn
      (fun x hx => (Real.rpow_pos_of_pos (hI hx) _).ne')
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, hs⟩ hcont
  refine ⟨m, hm, fun r hmr hrs => le_antisymm ?_ ?_⟩
  · apply envelopeB_le_of_forall μ (hm.1.trans hmr) t
    intro x hx hxr
    have hr := zero_lt_one.trans_le (hm.1.trans hmr)
    rw [int_record_weight μ hr (zero_lt_one.trans_le hx), ← scaleRA_one μ m t,
      int_record_weight μ hr (hI hm)]
    exact mul_le_mul_of_nonneg_left (hmax ⟨hx, hxr.trans hrs⟩) (Real.rpow_nonneg hr.le _)
  · simpa only [scaleRA_one] using
      le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hm.1 hmr t

private theorem int_record_normalized_tendsto (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (hrough : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t)
    (s t : ℕ → ℝ) (hs : ∀ j, 1 ≤ s j) (ht : ∀ j, |t j| ≤ 1)
    (hlarge : Tendsto s atTop atTop) :
    Tendsto (fun j => scaleR μ (s j) (t j) / (s j) ^ (1 / 10 : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun x : ℝ => x ^ ((1 / 6 : ℝ) - 1 / 10)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) ((hpow.comp hlarge).const_mul_atTop hc)
  have hsj := zero_lt_one.trans_le (hs j)
  change c * (s j) ^ ((1 / 6 : ℝ) - 1 / 10) ≤ _
  rw [Real.rpow_sub hsj, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hrough _ (ht j) _ (hs j)) (Real.rpow_nonneg hsj.le _)

/-- The ceiling of an envelope record is within twice the single-length scale.
Every fixed dilation eventually lies on the same rescaled plateau. -/
theorem int_rounded_envelope_records (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (hrough : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 6 : ℝ) ≤ scaleR μ s t)
    (s t : ℕ → ℝ) (hs : ∀ j, 1 ≤ s j) (ht : ∀ j, |t j| ≤ 1)
    (hdiv : Tendsto (fun j =>
      envelopeB μ (1 / 10) 1 (s j) (t j) /
        scaleR μ (s j) (t j)) atTop atTop) :
    let B := envelopeB μ (1 / 10) 1
    ∃ n : ℕ → ℕ, (∀ j, 1 ≤ n j) ∧ Tendsto n atTop atTop ∧
      (∀ j, B (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) ∧
      ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
        B (k * n j) (t j) = k ^ (1 / 10 : ℝ) * B (n j) (t j) := by
  classical
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) ≤ 1 / 2 := by norm_num
  choose m hm hplateau using fun j => int_record_exists μ (hs j) (t j)
  have hm₀ (j : ℕ) : 0 < m j := zero_lt_one.trans_le (hm j).1
  have hs₀ (j : ℕ) : 0 < s j := zero_lt_one.trans_le (hs j)
  have hgap : Tendsto (fun j => s j / m j) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    have hK : 0 ≤ max 1 K := zero_le_one.trans (le_max_left ..)
    filter_upwards [hdiv.eventually_ge_atTop ((max 1 K) ^ (1 / 10 : ℝ))] with j hj
    have hR := (scaleR_spec μ (hs₀ j) (t j)).1
    have hmon := scaleR_mono μ (hm₀ j) (hm j).2 (t j)
    have hratio : envelopeB μ (1 / 10) 1 (s j) (t j) / scaleR μ (s j) (t j) ≤
        (s j / m j) ^ (1 / 10 : ℝ) := by
      rw [hplateau j (s j) (hm j).2 le_rfl, div_le_iff₀ hR]
      exact mul_le_mul_of_nonneg_left hmon (Real.rpow_nonneg (div_nonneg (hs₀ j).le (hm₀ j).le) _)
    exact (le_max_right 1 K).trans
      ((Real.rpow_le_rpow_iff hK (div_nonneg (hs₀ j).le (hm₀ j).le) hρ).1 (hj.trans hratio))
  have hslarge : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => div_le_self (hs₀ j).le (hm j).1) hgap
  have hm_large : Tendsto m atTop atTop := by
    have hscore := int_record_normalized_tendsto μ hc hrough s t hs ht hslarge
    obtain ⟨_, C, _, hC, hbound⟩ := scaleRA_rough μ
    apply tendsto_atTop.2
    intro M
    filter_upwards [hscore.eventually_gt_atTop (C * (1 + Real.sqrt M))] with j hj
    by_contra! hsmall
    have hmax : scaleR μ (s j) (t j) / (s j) ^ (1 / 10 : ℝ) ≤
        scaleR μ (m j) (t j) / (m j) ^ (1 / 10 : ℝ) := by
      have h := scaleRA_le_envelopeB μ hρ zero_lt_one (hs j) (t j)
      rw [scaleRA_one, hplateau j (s j) (hm j).2 le_rfl, ← scaleRA_one μ (m j) (t j),
        int_record_weight μ (hs₀ j) (hm₀ j)] at h
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (hs₀ j) _), mul_comm]
      exact h
    have hu := (hbound (t j) ((ht j).trans (by norm_num)) 1 (m j) le_rfl (hm₀ j)).2
    rw [scaleRA_one, one_pow, one_mul] at hu
    have hmden := Real.one_le_rpow (hm j).1 hρ.le
    have hRm := (scaleR_spec μ (hm₀ j) (t j)).1
    exact hj.not_ge (hmax.trans ((div_le_self hRm.le hmden).trans
      (hu.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.sqrt_le_sqrt hsmall.le) 1) hC.le))))
  let n : ℕ → ℕ := fun j => ⌈m j⌉₊
  have hmn (j : ℕ) : m j ≤ (n j : ℝ) := Nat.le_ceil _
  have hn₂ (j : ℕ) : (n j : ℝ) ≤ 2 * m j := by
    have h := Nat.ceil_lt_add_one (hm₀ j).le
    linarith only [h, (hm j).1]
  refine ⟨n, fun j => ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (hm j).1.trans (hmn j)
  · apply tendsto_atTop.2
    intro N
    filter_upwards [hm_large.eventually_ge_atTop (N : ℝ)] with j hj
    exact_mod_cast hj.trans (hmn j)
  · intro j
    have hratio : 1 ≤ (n j : ℝ) / m j :=
      (le_div_iff₀ (hm₀ j)).2 (by simpa only [one_mul] using hmn j)
    have hratio₂ : (n j : ℝ) / m j ≤ 2 := (div_le_iff₀ (hm₀ j)).2 (hn₂ j)
    have htime := (envelopeB_time μ hρ hρ' zero_lt_one (hm j).1 hratio (t j)).2
    rw [div_mul_cancel₀ _ (hm₀ j).ne', hplateau j (m j) le_rfl (hm j).2,
      div_self (hm₀ j).ne', Real.one_rpow, one_mul] at htime
    calc
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ Real.sqrt ((n j : ℝ) / m j) * scaleR μ (m j) (t j) :=
      htime
      _ ≤ 2 * scaleR μ (n j) (t j) :=
        mul_le_mul ((Real.sqrt_le_sqrt hratio₂).trans (by norm_num))
          (scaleR_mono μ (hm₀ j) (hmn j) (t j)) (scaleR_spec μ (hm₀ j) (t j)).1.le
          (by norm_num)
  · intro k hk
    filter_upwards [hgap.eventually_ge_atTop (2 * k)] with j hj
    have hk₀ := zero_lt_one.trans_le hk
    have hn_le_kn : (n j : ℝ) ≤ k * n j :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hk
    have hkn : k * (n j : ℝ) ≤ s j := calc
      k * (n j : ℝ) ≤ k * (2 * m j) := mul_le_mul_of_nonneg_left (hn₂ j) hk₀.le
      _ = (2 * k) * m j := by ring
      _ ≤ s j := (le_div_iff₀ (hm₀ j)).1 hj
    rw [hplateau j _ ((hmn j).trans hn_le_kn) hkn,
      hplateau j _ (hmn j) (hn_le_kn.trans hkn),
      mul_div_assoc, Real.mul_rpow hk₀.le (div_nonneg (Nat.cast_nonneg _) (hm₀ j).le),
      mul_assoc]

end FPPLattice

end
