/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeAngularRows

/-! # Native Angular Limit -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}

/-- The equally spaced dates of the grid with `n + 1` intervals on `[0, T]`. -/
abbrev date (T : ℝ≥0) (n : ℕ) :=
  nativeMartingaleUniformDate T (n + 1)
/-- Sums sine or cosine-minus-one of the successive angular increments. -/
def angleSum (T : ℝ≥0) (f : ℝ≥0 → ℝ) (r : Bool) (n : ℕ) :=
  ∑ k ∈ range (n + 1),
    let δ := f (date T n (k + 1)) - f (date T n k)
    if r then Real.cos δ - 1 else Real.sin δ

theorem small_step {f : ℝ≥0 → ℝ} (c : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n + 1, |f (date T n (k + 1)) - f (date T n k)| < ε := by
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ) T)
        (c.comp continuous_real_toNNReal).continuousOn)
      ε hε
  have mesh : Tendsto (fun n : ℕ => (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [mesh.eventually (Iio_mem_nhds hδ)] with n hn
  intro k hk
  have mem (j : ℕ) : (date T n j : ℝ) ∈ Set.Icc (0 : ℝ) T :=
    ⟨(date T n j).coe_nonneg, native_martingale_uniform_date_le T _ _⟩
  have e : dist (date T n (k + 1) : ℝ) (date T n k : ℝ) < δ := by
    rw [Real.dist_eq,
      abs_of_nonneg
        (sub_nonneg.mpr
          (show (date T n k : ℝ) ≤ date T n (k + 1) from
            native_martingale_uniform_date_mono T (n + 1) (Nat.le_succ k)))]
    unfold date
    rw [native_martingale_uniform_date_val T (Nat.succ_pos n) hk,
      native_martingale_uniform_date_val T (Nat.succ_pos n) hk.le,
      native_uniform_physical_lag, sub_zero]
    exact hn
  simpa only [Function.comp_apply, Real.toNNReal_coe, Real.dist_eq] using
    hu _ (mem _) _ (mem _) e

theorem chord_error (a ε : ℝ) (he : |a| < ε) (ha : |a| < Real.pi / 2) :
    |Real.sin a - a| ≤ ε * (1 - Real.cos a) := by
  have h : Real.sin a - a = a * (Real.sinc a - 1) := by
    by_cases e : a = 0
    · simp [e]
    rw [Real.sinc_of_ne_zero e]
    field_simp
  rw [h, abs_mul, abs_sub_comm _ 1, abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one a))]
  exact
    mul_le_mul he.le (sub_le_sub_left (Real.cos_le_sinc ha) _)
      (sub_nonneg.mpr (Real.sinc_le_one _)) (abs_nonneg a |>.trans he.le)

theorem angle_recover {f : ℝ≥0 → ℝ} (c : Continuous f) (T : ℝ≥0) {a b : ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (ha : Tendsto (fun n => angleSum T f false (φ n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => angleSum T f true (φ n)) atTop (𝓝 b)) : a = f T - f 0 := by
  have e (δ : ℝ) (hδ : 0 < δ) : |a - (f T - f 0)| ≤ δ * (-b) := by
    apply le_of_tendsto_of_tendsto ((ha.sub_const (f T - f 0)).abs) (hb.neg.const_mul δ)
    filter_upwards [hφ.eventually (small_step c T hδ),
      hφ.eventually (small_step c T (half_pos Real.pi_pos))] with n hn hp
    let t := date T (φ n)
    have e0 : t 0 = 0 := by
      simpa only [part, min_eq_right (native_martingale_uniform_date_le _ _ _)] using
        part_first T T (φ n)
    have e1 : t (φ n + 1) = T := by
      simpa only [part, min_eq_right (native_martingale_uniform_date_le _ _ _),
        min_self] using part_last T T (φ n)
    have hx : (∑ k ∈ range (φ n + 1), (f (t (k + 1)) - f (t k))) = f T - f 0 := by
      simpa only [e0, e1] using sum_range_sub (fun k => f (t k)) (φ n + 1)
    simp only [angleSum, Bool.false_eq_true, ite_false, ite_true]
    rw [← hx, ← sum_sub_distrib, ← sum_neg_distrib, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [neg_sub]
    exact chord_error _ _ (hn k (mem_range.mp hk)) (hp k (mem_range.mp hk))
  have le :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |a - (f T - f 0)|))
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ)))).mul_const
        (-b))
      (eventually_nhdsWithin_of_forall fun δ h => e δ h)
  rw [zero_mul] at le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)
end Circle
end Bridge
end C201.AppendixB.Path
