/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualProfileWithInitialHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Ring

/-! # Eq15 Native Profile Clip Limit -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The printed local depletion rate evaluated at the actual limiting
profile, on the entire positive depth axis. -/
@[expose] def eq15NativeDepletionRate (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), max (h t-x) 0

private theorem eq15_native_clipping_point (a b v w : ℝ) :
    |max (a-v) 0 - max (b-w) 0| ≤ |a-b| + |v-w| := by
  have h := MeasureTheory.Lp.lipschitzWith_pos_part.dist_le_mul (a-v) (b-w)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  exact h.trans (by
    rw [show a-v-(b-w) = (a-b) + (w-v) by ring]
    simpa only [abs_sub_comm w v] using abs_add_le (a-b) (w-v))

/-- Positive-part profile integrals converge under the true all-real L¹
profile convergence and a convergent normalized integer quota. No
differentiability or no-atoms condition on h is needed. -/
theorem eq15_native_profile_clip_limit (g : ℝ → ℝ → ℝ) (h q : ℝ → ℝ) {C x : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hh : Antitone h)
    (hs : ∀ t, C ≤ t → h t = 0)
    (hg : ∀ᶠ R : ℝ in atTop, Antitone (g R) ∧ ∀ t, C ≤ t → g R t = 0)
    (hLp : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 x)) :
    Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, max (g R t-q R) 0) atTop
      (𝓝 (eq15NativeDepletionRate h x)) := by
  let ρ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) C)
  let : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have sub : Ioc (0 : ℝ) C ⊆ Ioi 0 := fun _ ht => ht.1
  have hz (t : ℝ) (ht : t ∈ Ioi (0 : ℝ) \ Ioc 0 C) : C ≤ t := by
    apply le_of_not_ge
    exact fun h => ht.2 ⟨ht.1, h⟩
  have hRate : (∫ t, max (h t-x) 0 ∂ρ) = eq15NativeDepletionRate h x := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub
    intro t ht
    rw [hs t (hz t ht), zero_sub, max_eq_right (neg_nonpos.mpr hx)]
  have hIh : Integrable h ρ := (hh.intervalIntegrable (μ:=volume) (a:=0) (b:=C)).1
  rw [← hRate, tendsto_iff_dist_tendsto_zero]
  have hMeas : ρ.real univ = C := by
    change (volume.restrict (Ioc (0 : ℝ) C)).real univ = C
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hC, sub_zero]
  have hEr0 : Tendsto (fun R => C*|q R-x|) atTop (𝓝 0) := by
    have ht := (hq.sub (tendsto_const_nhds (x:=x))).abs.const_mul C
    simpa only [sub_self, abs_zero, mul_zero] using ht
  have hTot := hLp.add hEr0
  rw [zero_add] at hTot
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hTot
  filter_upwards [hg] with R hR
  have hIg : Integrable (g R) ρ := (hR.1.intervalIntegrable (μ:=volume) (a:=0) (b:=C)).1
  have hU : Integrable (fun t => max (g R t-q R) 0) ρ :=
    (hIg.sub (integrable_const (q R))).sup (integrable_const 0)
  have hV : Integrable (fun t => max (h t-x) 0) ρ :=
    (hIh.sub (integrable_const x)).sup (integrable_const 0)
  have hD : Integrable (fun t => |g R t-h t|) ρ := (hIg.sub hIh).abs
  have hEq : (∫ t, |g R t-h t| ∂ρ) = ∫ t in Ioi (0 : ℝ), |g R t-h t| := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub
    intro t ht
    rw [hR.2 t (hz t ht), hs t (hz t ht), sub_self, abs_zero]
  change dist (∫ t, max (g R t-q R) 0 ∂ρ) (∫ t, max (h t-x) 0 ∂ρ) ≤ _
  simp only [Real.dist_eq]
  rw [← integral_sub hU hV]
  conv_lhs => rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, ‖max (g R t-q R) 0 - max (h t-x) 0‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, |g R t-h t| + |q R-x| ∂ρ := by
      apply integral_mono (hU.sub hV).norm (hD.add (integrable_const _))
      intro t
      change ‖max (g R t-q R) 0 - max (h t-x) 0‖ ≤ |g R t-h t| + |q R-x|
      rw [Real.norm_eq_abs]
      exact eq15_native_clipping_point (g R t) (h t) (q R) x
    _ = _ := by
      rw [integral_add hD (integrable_const _), hEq, integral_const, smul_eq_mul, hMeas]

end C181Broader
