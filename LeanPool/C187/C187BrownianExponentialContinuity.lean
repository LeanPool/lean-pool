/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Exponentiating a convergent occupation under a uniform second moment. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

private theorem exp_sub_exp_le_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Real.exp b - Real.exp a ≤ Real.exp c * (b - a) := by
  calc
    _ = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp b * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_pos _).le
    _ ≤ Real.exp c * (b - a) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbc) (sub_nonneg.mpr hab)

private theorem abs_exp_min_sub_exp_min_le (a b c : ℝ) :
    |Real.exp (min a c) - Real.exp (min b c)| ≤ Real.exp c * |a - b| := by
  have hmin : |min a c - min b c| ≤ |a - b| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (a - b))] using
      abs_min_sub_min_le_max a c b c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le)
  rcases le_total (min a c) (min b c) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using exp_sub_exp_le_of_le h (min_le_right b c)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_exp_le_of_le h (min_le_right a c)

private theorem exp_sub_exp_min_le (a c : ℝ) :
    Real.exp a - Real.exp (min a c) ≤ Real.exp (-c) * Real.exp (2 * a) := by
  rw [← Real.exp_add]
  rcases le_total a c with ha | ha
  · rw [min_eq_left ha, sub_self]
    exact (Real.exp_pos _).le
  · apply (sub_le_self _ (Real.exp_pos _).le).trans
    exact Real.exp_le_exp.mpr (by linarith)

theorem abs_exp_sub_exp_le_of_second_moment_clip (a b c : ℝ) :
    |Real.exp a - Real.exp b| ≤
      Real.exp c * |a - b| + Real.exp (-c) * (Real.exp (2 * a) + Real.exp (2 * b)) := by
  have ha := Real.exp_le_exp.mpr (min_le_left a c)
  have hb := Real.exp_le_exp.mpr (min_le_left b c)
  calc
    _ ≤ |Real.exp a - Real.exp (min a c)| +
        (|Real.exp (min a c) - Real.exp (min b c)| + |Real.exp (min b c) - Real.exp b|) :=
      (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ = (Real.exp a - Real.exp (min a c)) +
        (|Real.exp (min a c) - Real.exp (min b c)| + (Real.exp b - Real.exp (min b c))) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb), neg_sub]
    _ ≤ Real.exp (-c) * Real.exp (2 * a) +
        (Real.exp c * |a - b| + Real.exp (-c) * Real.exp (2 * b)) :=
      add_le_add (exp_sub_exp_min_le a c)
        (add_le_add (abs_exp_min_sub_exp_min_le a b c) (exp_sub_exp_min_le b c))
    _ = _ := by ring

/-- A uniform second moment makes exponentiation continuous in L¹ along an
L¹-convergent family. The input functions and the measure stay fixed. -/
theorem tendsto_integral_abs_exp_sub_of_l1 {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {u : ι → Ω → ℝ} {v : Ω → ℝ}
    (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (hDiff : ∀ i, Integrable (fun ω => |u i ω - v ω|) μ)
    (hU : ∀ i, Integrable (fun ω => Real.exp (2 * u i ω)) μ)
    (hV : Integrable (fun ω => Real.exp (2 * v ω)) μ)
    {K : ℝ}
    (hUbound : ∀ i, (∫ ω, Real.exp (2 * u i ω) ∂μ) ≤ K)
    (hVbound : (∫ ω, Real.exp (2 * v ω) ∂μ) ≤ K)
    (hlim : Tendsto (fun i => ∫ ω, |u i ω - v ω| ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, |Real.exp (u i ω) - Real.exp (v ω)| ∂μ) l (𝓝 0) := by
  have hBound (i : ι) (c : ℝ) :
      (∫ ω, |Real.exp (u i ω) - Real.exp (v ω)| ∂μ) ≤
        Real.exp c * (∫ ω, |u i ω - v ω| ∂μ) + Real.exp (-c) * (K + K) := by
    have hi := (hDiff i).const_mul (Real.exp c)
    have hj := ((hU i).add hV).const_mul (Real.exp (-c))
    have hm := continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp (hu i)).sub
      (Real.continuous_exp.measurable.comp hv))
    have hPoint (ω : Ω) := abs_exp_sub_exp_le_of_second_moment_clip (u i ω) (v ω) c
    have hI : Integrable (fun ω => |Real.exp (u i ω) - Real.exp (v ω)|) μ :=
      (hi.add hj).mono_nonneg hm.aestronglyMeasurable
        (ae_of_all μ fun _ => abs_nonneg _) (ae_of_all μ hPoint)
    calc
      _ ≤ ∫ ω, Real.exp c * |u i ω - v ω| +
          Real.exp (-c) * (Real.exp (2 * u i ω) + Real.exp (2 * v ω)) ∂μ :=
        integral_mono hI (hi.add hj) hPoint
      _ = Real.exp c * (∫ ω, |u i ω - v ω| ∂μ) +
          Real.exp (-c) * ((∫ ω, Real.exp (2 * u i ω) ∂μ) + ∫ ω, Real.exp (2 * v ω) ∂μ) := by
        calc
          _ = (∫ ω, Real.exp c * |u i ω - v ω| ∂μ) +
              (∫ ω, Real.exp (-c) * (Real.exp (2 * u i ω) + Real.exp (2 * v ω)) ∂μ) :=
            integral_add hi hj
          _ = _ := by
            rw [integral_const_mul, integral_const_mul]
            exact congrArg (fun b => Real.exp c * (∫ ω, |u i ω - v ω| ∂μ) + Real.exp (-c) * b)
              (integral_add (hU i) hV)
      _ ≤ _ := add_le_add_right
        (mul_le_mul_of_nonneg_left (add_le_add (hUbound i) hVbound) (Real.exp_pos (-c)).le) _
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hTail : Tendsto (fun c : ℝ => Real.exp (-c) * (K + K)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul tendsto_const_nhds
  obtain ⟨c, hc⟩ := ((tendsto_order.1 hTail).2 _ (half_pos hε)).exists
  have he : 0 < Real.exp c := Real.exp_pos _
  have hε' : 0 < (ε / 2) / Real.exp c := div_pos (half_pos hε) he
  filter_upwards [(tendsto_order.1 hlim).2 _ hε'] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (hBound i c).trans_lt <| by
    have hhalf := (lt_div_iff₀ he).mp hi
    rw [mul_comm] at hhalf
    linarith

end C187.PassB
