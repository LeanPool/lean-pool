/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCrossGrid

/-! Truncated compensators are ordinary left sums, including the last partial cell. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- Integrates the real-valued process from zero to the specified time. -/
def area (a : Proc Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), a u.toNNReal ω

/-- Stops the real process at the deterministic time `R`. -/
def cut (R : ℝ≥0) (a : Proc Ω) : Proc Ω := fun r => a (min r R)

/-- Truncates the uniform grid dates on `[0, T]` at the stopping time `r`. -/
def part (T r : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  min r (nativeMartingaleUniformDate T (n + 1) k)

theorem part_mono (T r : ℝ≥0) (n : ℕ) : Monotone (part T r n) := fun _ _ h =>
  min_le_min_left _ (native_martingale_uniform_date_mono _ _ h)

theorem part_first (T r : ℝ≥0) (n : ℕ) : part T r n 0 = 0 := by
  have h : nativeMartingaleUniformDate T (n + 1) 0 = 0 := by
    apply Subtype.ext
    change (nativeMartingaleUniformDate T (n + 1) 0 : ℝ) = 0
    rw [native_martingale_uniform_date_val T (show 0 < n + 1 by omega) (Nat.zero_le _)]
    simp [nativeUniformPhysicalDate]
  simp [part, h]

theorem part_last (T r : ℝ≥0) (n : ℕ) : part T r n (n + 1) = min r T := by
  have h : nativeMartingaleUniformDate T (n + 1) (n + 1) = T := by
    apply Subtype.ext
    change (nativeMartingaleUniformDate T (n + 1) (n + 1) : ℝ) = (T : ℝ)
    rw [native_martingale_uniform_date_val T (show 0 < n + 1 by omega) (le_refl _)]
    simp [nativeUniformPhysicalDate, show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [part, h]

theorem piece_sum_bound (T r : ℝ≥0) (n : ℕ) (f : ℕ → ℝ) (L : ℝ)
    (h : ∀ k < n + 1, ‖f k‖ ≤ L * ((part T r n (k + 1) : ℝ) - (part T r n k : ℝ))) :
    ‖∑ k ∈ range (n + 1), f k‖ ≤ L * (min r T : ℝ≥0) := by
  refine
    ((norm_sum_le _ _).trans (sum_le_sum (fun k hk => h k (mem_range.mp hk)))).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun k => (part T r n k : ℝ)), part_last, part_first]
  simp

/-- Sums left-grid integrand values against increments of the truncated primitive. -/
def leftArea (T r : ℝ≥0) (H a : Proc Ω) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (n + 1),
    H (nativeMartingaleUniformDate T (n + 1) k) ω *
      (area a (part T r n (k + 1)) ω - area a (part T r n k) ω)

theorem area_sub (a : Proc Ω) (ω : Ω) (ha : Continuous (fun t => a t ω)) (s t : ℝ≥0) :
    area a t ω - area a s ω = ∫ u in (s : ℝ)..(t : ℝ), a u.toNNReal ω := by
  have hi (x y : ℝ) : IntervalIntegrable (fun u => a u.toNNReal ω) volume x y :=
    (ha.comp continuous_real_toNNReal).intervalIntegrable x y
  unfold area
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (0 : ℝ) s) (hi s t),
    add_sub_cancel_left]

theorem leftArea_bound (T r : ℝ≥0) (H a : Proc Ω) (n : ℕ) (ω : Ω)
    (ha : Continuous (fun t => a t ω)) {C K : ℝ} (hc : 0 ≤ C) (hh : ∀ t, ‖H t ω‖ ≤ C)
    (hb : ∀ t, ‖a t ω‖ ≤ K) : ‖leftArea T r H a n ω‖ ≤ C * K * (min r T : ℝ≥0) := by
  apply piece_sum_bound
  intro k _
  rw [norm_mul, area_sub _ _ ha]
  have l : (part T r n k : ℝ) ≤ part T r n (k + 1) := part_mono T r n (Nat.le_succ k)
  rw [mul_assoc C K]
  exact
    mul_le_mul (hh _)
      ((intervalIntegral.norm_integral_le_of_norm_le_const
            (fun u _ => hb u.toNNReal)).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr l)]))
      (norm_nonneg _) hc

theorem leftArea_tendsto (T r : ℝ≥0) (H a : Proc Ω) (ω : Ω) (hh : Continuous (fun t => H t ω))
    (ha : Continuous (fun t => a t ω)) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ t, ‖a t ω‖ ≤ K) :
    Tendsto (fun n => leftArea T r H a n ω) atTop (𝓝 (area (H * a) (min r T) ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z := ε / (K * (T : ℝ) + 1)
  have hz : 0 < z := by unfold z; positivity
  have hzt : z * K * (T : ℝ) < ε := by
    dsimp [z]
    rw [show ε / (K * (T : ℝ) + 1) * K * (T : ℝ) = (K * (T : ℝ) * ε) / (K * (T : ℝ) + 1) by
        ring,
      div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ) T)
        (hh.comp continuous_real_toNNReal).continuousOn)
      z hz
  have mesh : Tendsto (fun n : ℕ => (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [mesh.eventually (Iio_mem_nhds hδ)] with n hn
  let t := nativeMartingaleUniformDate T (n + 1)
  let p := part T r n
  let E (k : ℕ) :=
    H (t k) ω * (area a (p (k + 1)) ω - area a (p k) ω) -
      (area (H * a) (p (k + 1)) ω - area (H * a) (p k) ω)
  have eq : leftArea T r H a n ω - area (H * a) (min r T) ω = ∑ k ∈ range (n + 1), E k := by
    unfold E
    rw [sum_sub_distrib, sum_range_sub (fun k => area (H * a) (p k) ω)]
    simp only [p, part_last, part_first, show area (H * a) 0 ω = 0 by simp [area], sub_zero]
    rfl
  rw [dist_eq_norm, eq]
  refine
    (piece_sum_bound T r n E (z * K) ?_).trans_lt
      ((mul_le_mul_of_nonneg_left (show (min r T : ℝ≥0) ≤ (T : ℝ) from min_le_right r T)
            (mul_nonneg hz.le hk)).trans_lt
        hzt)
  intro k hkn
  have hp : (p k : ℝ) ≤ p (k + 1) := part_mono T r n (Nat.le_succ k)
  have hac : Continuous (fun t => (H * a) t ω) := hh.mul ha
  have ha₁ : Continuous (fun u : ℝ => a u.toNNReal ω) := ha.comp continuous_real_toNNReal
  have ha₂ : Continuous (fun u : ℝ => (H * a) u.toNNReal ω) :=
    hac.comp continuous_real_toNNReal
  change ‖E k‖ ≤ z * K * ((p (k + 1) : ℝ) - (p k : ℝ))
  unfold E
  rw [area_sub a ω ha, area_sub (H * a) ω hac, ← intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_sub ((ha₁.intervalIntegrable _ _).const_mul _)
      (ha₂.intervalIntegrable _ _)]
  rw [← abs_of_nonneg (sub_nonneg.mpr hp)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu'
  rw [uIoc_of_le hp] at hu'
  have low : (t k : ℝ) ≤ u := by
    by_cases l : t k ≤ r
    · have hpk : p k = t k := min_eq_right l
      simpa only [hpk] using hu'.1.le
    · exact
        False.elim
          ((not_lt_of_ge
              ((show p (k + 1) ≤ p k by
                  change min r _ ≤ min r (t k)
                  rw [min_eq_left (le_of_not_ge l)]
                  exact min_le_left _ _) :
                (p (k + 1) : ℝ) ≤ p k))
            (hu'.1.trans_le hu'.2))
  have high : u ≤ (t (k + 1) : ℝ) :=
    hu'.2.trans (show (p (k + 1) : ℝ) ≤ t (k + 1) from min_le_right _ _)
  have old : (t k : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨(t k).coe_nonneg, native_martingale_uniform_date_le T _ _⟩
  have mid : u ∈ Icc (0 : ℝ) T :=
    ⟨old.1.trans low, high.trans (native_martingale_uniform_date_le T _ _)⟩
  have lag : (t (k + 1) : ℝ) - (t k : ℝ) = (T : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    unfold t
    rw [native_martingale_uniform_date_val T (Nat.succ_pos n) hkn,
      native_martingale_uniform_date_val T (Nat.succ_pos n) hkn.le,
      native_uniform_physical_lag, sub_zero]
  have hd : dist (t k : ℝ) u < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr low)]
    exact ((sub_le_sub_right high _).trans_eq lag).trans_lt hn
  have h := hu _ old _ mid hd
  simp only [Function.comp_apply, Real.toNNReal_coe, dist_eq_norm] at h
  simp only [Pi.mul_apply, ← sub_mul, norm_mul]
  exact mul_le_mul h.le (hb _) (norm_nonneg _) hz.le

end Bridge
end C201.AppendixB.Path
