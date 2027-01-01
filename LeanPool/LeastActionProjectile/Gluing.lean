/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Functions made of two pieces

Continuity, derivative on the right and integral of a function that follows `u` before the time `T`
and `v` from `T` on.
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-- `u` before the time `T`, `v` from `T` on. -/
noncomputable def glue (T : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ := if t < T then u t else v t

theorem glue_left {T : ℝ} {u v : ℝ → ℝ} {t : ℝ} (h : t < T) : glue T u v t = u t := by
  simp [glue, h]

theorem glue_right {T : ℝ} {u v : ℝ → ℝ} {t : ℝ} (h : T ≤ t) : glue T u v t = v t := by
  simp [glue, not_lt.2 h]

theorem glue_continuous {T : ℝ} {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : u T = v T) : Continuous (glue T u v) := by
  have : glue T u v = fun t ↦ if T ≤ t then v t else u t := by
    ext t
    rcases lt_or_ge t T with ht | ht
    · simp [glue_left ht, not_le.2 ht]
    · simp [glue_right ht, ht]
  rw [this]
  exact Continuous.if_le hv hu continuous_const continuous_id fun t ht ↦ by rw [← ht, h]

theorem glue_deriv {T : ℝ} {u v u' v' : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (u' t) (Ioi t) t) (hv : HasDerivWithinAt v (v' t) (Ioi t) t) :
    HasDerivWithinAt (glue T u v) (glue T u' v' t) (Ioi t) t := by
  rcases lt_or_ge t T with ht | ht
  · rw [glue_left ht]
    refine hu.congr_of_eventuallyEq ?_ (glue_left ht)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs using glue_left hs
  · rw [glue_right ht]
    exact hv.congr (fun s hs ↦ glue_right (ht.trans (le_of_lt hs))) (glue_right ht)

theorem glue_integral {a T b : ℝ} {u v : ℝ → ℝ} (haT : a ≤ T) (hTb : T ≤ b)
    (hu : IntervalIntegrable u MeasureTheory.volume a T)
    (hv : IntervalIntegrable v MeasureTheory.volume T b) :
    IntervalIntegrable (glue T u v) MeasureTheory.volume a b ∧
      ∫ t in a..b, glue T u v t = (∫ t in a..T, u t) + ∫ t in T..b, v t := by
  have h1 : IntervalIntegrable (glue T u v) MeasureTheory.volume a T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le haT] at hu ⊢
    exact hu.congr_fun (fun t ht ↦ (glue_left ht.2).symm) measurableSet_Ioo
  have h2 : IntervalIntegrable (glue T u v) MeasureTheory.volume T b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hTb] at hv ⊢
    exact hv.congr_fun (fun t ht ↦ (glue_right ht.1.le).symm) measurableSet_Ioo
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton T)]
      with t ht hm
    rw [uIoc_of_le haT] at hm
    exact glue_left (lt_of_le_of_ne hm.2 ht)
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t hm ↦ ?_)
    rw [uIoc_of_le hTb] at hm
    exact glue_right hm.1.le

end LeastActionProjectile
