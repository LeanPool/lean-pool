/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparisons of the scale envelopes

The bounded supremum transfers the length, amplitude, and slope bounds to the
envelope. The upper time bound uses a separate comparison for lengths above
the original cutoff.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem scScale_bddAbove (μ : PtNorm 1) {ρ A s : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (t : ℝ) : BddAbove ((fun m : ℝ => (s / m) ^ ρ * scaleRA μ A m t) '' Icc 1 s) := by
  refine ⟨s ^ ρ * scaleRA μ A s t, ?_⟩
  rintro _ ⟨m, ⟨hm, hms⟩, rfl⟩
  have hm₀ := zero_lt_one.trans_le hm
  have hs₀ := hm₀.trans_le hms
  have hdiv : 1 ≤ s / m := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hms)
  have htime := (scaleRA_time μ hA hm₀ hdiv t).1
  rw [div_mul_cancel₀ _ hm₀.ne'] at htime
  exact mul_le_mul
    (Real.rpow_le_rpow (div_nonneg hs₀.le hm₀.le) (div_le_self hs₀.le hm) hρ.le) htime
    (scaleRA_spec μ hA hm₀ t).1.le (Real.rpow_nonneg hs₀.le _)

theorem le_envelopeB (μ : PtNorm 1) {ρ A s m : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hm : 1 ≤ m)
    (hms : m ≤ s) (t : ℝ) :
    (s / m) ^ ρ * scaleRA μ A m t ≤ envelopeB μ ρ A s t :=
  le_csSup (scScale_bddAbove μ hρ hA t) ⟨m, ⟨hm, hms⟩, rfl⟩

theorem envelopeB_le_of_forall (μ : PtNorm 1) {ρ A s K : ℝ} (hs : 1 ≤ s) (t : ℝ)
    (h : ∀ m : ℝ, 1 ≤ m → m ≤ s → (s / m) ^ ρ * scaleRA μ A m t ≤ K) :
    envelopeB μ ρ A s t ≤ K := by
  change sSup ((fun m : ℝ => (s / m) ^ ρ * scaleRA μ A m t) '' Icc 1 s) ≤ K
  refine csSup_le ⟨_, 1, ⟨le_rfl, hs⟩, rfl⟩ ?_
  rintro _ ⟨m, ⟨hm, hms⟩, rfl⟩
  exact h m hm hms

theorem scaleRA_le_envelopeB (μ : PtNorm 1) {ρ A s : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hs : 1 ≤ s)
    (t : ℝ) : scaleRA μ A s t ≤ envelopeB μ ρ A s t := by
  have h := le_envelopeB μ hρ hA hs (le_refl s) t
  rwa [div_self (zero_lt_one.trans_le hs).ne', Real.one_rpow, one_mul] at h

private theorem scScale_rpow_le_sqrt {ρ x : ℝ} (hρ' : ρ ≤ 1 / 2) (hx : 1 ≤ x) :
    x ^ ρ ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx hρ'

private theorem scScale_weight_mul_sqrt {ρ s m : ℝ} (hρ' : ρ ≤ 1 / 2) (hm : 0 < m)
    (hms : m ≤ s) : (s / m) ^ ρ * Real.sqrt m ≤ Real.sqrt s := by
  have hs := hm.trans_le hms
  have hdiv : 1 ≤ s / m := (le_div_iff₀ hm).2 (by simpa only [one_mul] using hms)
  calc
    (s / m) ^ ρ * Real.sqrt m ≤ Real.sqrt (s / m) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right (scScale_rpow_le_sqrt hρ' hdiv) (Real.sqrt_nonneg _)
    _ = Real.sqrt s := by
      rw [← Real.sqrt_mul (div_nonneg hs.le hm.le), div_mul_cancel₀ _ hm.ne']

theorem envelopeB_time (μ : PtNorm 1) {ρ A s r : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hA : 0 < A)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (t : ℝ) :
    r ^ ρ * envelopeB μ ρ A s t ≤ envelopeB μ ρ A (r * s) t ∧
      envelopeB μ ρ A (r * s) t ≤ Real.sqrt r * envelopeB μ ρ A s t := by
  have hs₀ := zero_lt_one.trans_le hs
  have hr₀ := zero_lt_one.trans_le hr
  have hsr : s ≤ r * s := le_mul_of_one_le_left hs₀.le hr
  constructor
  · rw [mul_comm (r ^ ρ), ← le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
    apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    have hm₀ := zero_lt_one.trans_le hm
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
    calc
      (s / m) ^ ρ * scaleRA μ A m t * r ^ ρ = (r * s / m) ^ ρ * scaleRA μ A m t := by
        rw [mul_div_assoc, Real.mul_rpow hr₀.le (div_nonneg hs₀.le hm₀.le)]
        ring
      _ ≤ _ := le_envelopeB μ hρ hA hm (hms.trans hsr) t
  · apply envelopeB_le_of_forall μ (hs.trans hsr) t
    intro m hm hmr
    have hm₀ := zero_lt_one.trans_le hm
    by_cases hms : m ≤ s
    · calc
        (r * s / m) ^ ρ * scaleRA μ A m t =
            r ^ ρ * ((s / m) ^ ρ * scaleRA μ A m t) := by
          rw [mul_div_assoc, Real.mul_rpow hr₀.le (div_nonneg hs₀.le hm₀.le), mul_assoc]
        _ ≤ Real.sqrt r * ((s / m) ^ ρ * scaleRA μ A m t) :=
          mul_le_mul_of_nonneg_right (scScale_rpow_le_sqrt hρ' hr)
            (mul_nonneg (Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) _)
              (scaleRA_spec μ hA hm₀ t).1.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_envelopeB μ hρ hA hm hms t) (Real.sqrt_nonneg _)
    · have hsm := le_of_not_ge hms
      have hratio : 1 ≤ m / s := (le_div_iff₀ hs₀).2 (by simpa only [one_mul] using hsm)
      have ht := (scaleRA_time μ hA hs₀ hratio t).2
      rw [div_mul_cancel₀ _ hs₀.ne'] at ht
      have hsqrt : (r * s / m) ^ ρ * Real.sqrt (m / s) ≤ Real.sqrt r := by
        have hquot : m / s ≤ r := (div_le_iff₀ hs₀).2 hmr
        have hweight := scScale_weight_mul_sqrt hρ' (div_pos hm₀ hs₀) hquot
        rw [div_div_eq_mul_div] at hweight
        exact hweight
      calc
        (r * s / m) ^ ρ * scaleRA μ A m t ≤
            (r * s / m) ^ ρ * (Real.sqrt (m / s) * scaleRA μ A s t) :=
          mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (div_nonneg (mul_pos hr₀ hs₀).le hm₀.le) _)
        _ ≤ Real.sqrt r * scaleRA μ A s t := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsqrt (scaleRA_spec μ hA hs₀ t).1.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (scaleRA_le_envelopeB μ hρ hA hs t) (Real.sqrt_nonneg _)

theorem envelopeB_amplitude (μ : PtNorm 1) {ρ A s b : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hs : 1 ≤ s)
    (hb : 1 ≤ b) (t : ℝ) :
    b * envelopeB μ ρ A s t ≤ envelopeB μ ρ (b * A) s t ∧
      envelopeB μ ρ (b * A) s t ≤ b ^ 2 * envelopeB μ ρ A s t := by
  have hb₀ := zero_lt_one.trans_le hb
  have hs₀ := zero_lt_one.trans_le hs
  constructor
  · rw [mul_comm b, ← le_div_iff₀ hb₀]
    apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    rw [le_div_iff₀ hb₀]
    have hm₀ := zero_lt_one.trans_le hm
    have hw := Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) ρ
    calc
      (s / m) ^ ρ * scaleRA μ A m t * b = (s / m) ^ ρ * (b * scaleRA μ A m t) := by ring
      _ ≤ (s / m) ^ ρ * scaleRA μ (b * A) m t :=
        mul_le_mul_of_nonneg_left (scaleRA_amplitude μ hA hm₀ hb t).1 hw
      _ ≤ _ := le_envelopeB μ hρ (mul_pos hb₀ hA) hm hms t
  · apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    have hm₀ := zero_lt_one.trans_le hm
    have hw := Real.rpow_nonneg (div_nonneg hs₀.le hm₀.le) ρ
    calc
      (s / m) ^ ρ * scaleRA μ (b * A) m t ≤ (s / m) ^ ρ * (b ^ 2 * scaleRA μ A m t) :=
        mul_le_mul_of_nonneg_left (scaleRA_amplitude μ hA hm₀ hb t).2 hw
      _ = b ^ 2 * ((s / m) ^ ρ * scaleRA μ A m t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_envelopeB μ hρ hA hm hms t) (sq_nonneg _)

theorem envelopeB_mono_amplitude (μ : PtNorm 1) {ρ A A' s : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (hAA' : A ≤ A') (hs : 1 ≤ s) (t : ℝ) : envelopeB μ ρ A s t ≤ envelopeB μ ρ A' s t := by
  have hb : 1 ≤ A' / A := (le_div_iff₀ hA).2 (by simpa only [one_mul] using hAA')
  have h := (envelopeB_amplitude μ hρ hA hs hb t).1
  rw [div_mul_cancel₀ _ hA.ne'] at h
  have hpos := (scaleRA_spec μ hA (zero_lt_one.trans_le hs) t).1
  exact (le_mul_of_one_le_left (hpos.le.trans (scaleRA_le_envelopeB μ hρ hA hs t)) hb).trans h

theorem envelopeB_shift (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t t' A s : ℝ, 0 < A → 1 ≤ s →
      envelopeB μ ρ A s t' ≤ C * (envelopeB μ ρ A s t + A * Real.sqrt (s * |t' - t|)) := by
  obtain ⟨C, hC, hshift⟩ := scaleRA_shift μ
  refine ⟨C, hC, ?_⟩
  intro t t' A s hA hs
  apply envelopeB_le_of_forall μ hs t'
  intro m hm hms
  have hm₀ := zero_lt_one.trans_le hm
  have hw := Real.rpow_nonneg (div_nonneg (hm₀.trans_le hms).le hm₀.le) ρ
  let D := |t' - t|
  have hD : 0 ≤ D := abs_nonneg _
  have haux : (s / m) ^ ρ * (A * Real.sqrt (m * D)) ≤ A * Real.sqrt (s * D) := by
    rw [Real.sqrt_mul hm₀.le, Real.sqrt_mul (hm₀.trans_le hms).le]
    calc
      (s / m) ^ ρ * (A * (Real.sqrt m * Real.sqrt D)) =
          A * (((s / m) ^ ρ * Real.sqrt m) * Real.sqrt D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (scScale_weight_mul_sqrt hρ' hm₀ hms) (Real.sqrt_nonneg _))
          hA.le
  calc
    (s / m) ^ ρ * scaleRA μ A m t' ≤ (s / m) ^ ρ * (C * (scaleRA μ A m t + A * Real.sqrt (m * D)))
      :=
      mul_le_mul_of_nonneg_left (hshift t t' A m hA hm₀) hw
    _ = C * ((s / m) ^ ρ * scaleRA μ A m t + (s / m) ^ ρ * (A * Real.sqrt (m * D))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_envelopeB μ hρ hA hm hms t) haux) hC.le

theorem envelopeB_bounds (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 4 → ∀ A s : ℝ, 1 ≤ A → 1 ≤ s →
      c * A ^ 2 * s ^ ρ ≤ envelopeB μ ρ A s t ∧
        envelopeB μ ρ A s t ≤ C * A ^ 2 * Real.sqrt s := by
  obtain ⟨c, C, hc, hC, hrough⟩ := scaleRA_rough μ
  refine ⟨c, 2 * C, hc, mul_pos (by norm_num) hC, ?_⟩
  intro t ht A s hA hs
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨hlow, hhigh⟩ := hrough t ht A 1 hA zero_lt_one
  rw [Real.sqrt_one, mul_one] at hhigh
  constructor
  · have h := le_envelopeB μ hρ hA₀ le_rfl hs t
    rw [div_one] at h
    exact (mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg (zero_lt_one.trans_le hs).le _)).trans
      ((mul_comm (scaleRA μ A 1 t) (s ^ ρ)).le.trans h)
  · have hbase : scaleRA μ A 1 t ≤ 2 * C * A ^ 2 := by
      have hsq : A ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 1)]
      calc
        scaleRA μ A 1 t ≤ C * (A ^ 2 + A) := hhigh
        _ ≤ C * (A ^ 2 + A ^ 2) := mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hC.le
        _ = _ := by ring
    have htime := (envelopeB_time μ hρ hρ' hA₀ le_rfl hs t).2
    rw [mul_one] at htime
    have hlength : envelopeB μ ρ A 1 t ≤ scaleRA μ A 1 t := by
      apply envelopeB_le_of_forall μ le_rfl t
      intro m hm hms
      rw [le_antisymm hms hm, div_one, Real.one_rpow, one_mul]
    calc
      envelopeB μ ρ A s t ≤ Real.sqrt s * envelopeB μ ρ A 1 t := htime
      _ ≤ Real.sqrt s * (2 * C * A ^ 2) :=
        mul_le_mul_of_nonneg_left (hlength.trans hbase) (Real.sqrt_nonneg _)
      _ = _ := by ring

end FPPLattice

end
