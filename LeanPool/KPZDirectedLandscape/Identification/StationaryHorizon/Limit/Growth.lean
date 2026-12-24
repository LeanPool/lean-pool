/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.DZLaws
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Linear growth of a Brownian path with drift (memo §3.3, step 4)

For a two-sided Brownian motion `f` with drift `a` (any diffusion coefficient `v > 0`),
`f(x)/x → a` as `x → ±∞` almost surely, so the random constant
`C(f) = sup_x (|f x - f 0 - a x| - |x|)` is finite almost surely. Hence the closed events
`growthSet a C = {f | ∀ x, |f x - f 0 - a x| ≤ C + |x|}` exhaust the path space up to a null set,
and their complements have small probability for large `C` (`exists_growth_const`). Only this
soft bound is needed: the law of the initial path does not depend on `N`. -/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace KPZIdentification.StationaryHorizon

/-- Paths with `|f x - f 0 - a x| ≤ C + |x|` for all `x`. -/
@[expose] def growthSet (a C : ℝ) : Set C(ℝ, ℝ) := {f | ∀ x, |f x - f 0 - a * x| ≤ C + |x|}

theorem isClosed_growthSet (a C : ℝ) : IsClosed (growthSet a C) := by
  have : growthSet a C = ⋂ x : ℝ, {f : C(ℝ, ℝ) | |f x - f 0 - a * x| ≤ C + |x|} := by
    ext f; simp [growthSet]
  rw [this]
  exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const

theorem growthSet_mono (a : ℝ) {C C' : ℝ} (h : C ≤ C') : growthSet a C ⊆ growthSet a C' :=
  fun _ hf x => (hf x).trans (by linarith)

/-- Slopes at both ends give a linear growth bound. -/
theorem exists_mem_growthSet {f : C(ℝ, ℝ)} {a : ℝ} (h1 : HasSlope f a)
    (h2 : HasSlope (reflectPath f) a) : ∃ C : ℝ, f ∈ growthSet a C := by
  -- far to the right
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((h1.eventually (Metric.ball_mem_nhds a one_pos)).and (eventually_gt_atTop 0))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1
    ((h2.eventually (Metric.ball_mem_nhds a one_pos)).and (eventually_gt_atTop 0))
  set T := max (max T₁ T₂) 1
  have hfar : ∀ x, T ≤ |x| → |f x - a * x| ≤ |x| := by
    intro x hx
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx ⊢
      obtain ⟨hb, hpos⟩ := hT₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
      rw [Real.dist_eq] at hb
      have : f x - a * x = x * (f x / x - a) := by field_simp
      rw [this, abs_mul, abs_of_pos hpos]
      nlinarith [hb.le]
    · rw [abs_of_nonpos h0] at hx ⊢
      obtain ⟨hb, hpos⟩ := hT₂ (-x) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
      rw [Real.dist_eq, reflectPath_apply, neg_neg] at hb
      have hx0 : x ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
      have : f x - a * x = -((-x) * (-f x / -x - a)) := by field_simp
      rw [this, abs_neg, abs_mul, abs_of_pos hpos]
      nlinarith [hb.le]
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (f := fun x => f x - f 0 - a * x) (by fun_prop)
  refine ⟨max C₀ |f 0|, fun x => ?_⟩
  by_cases hx : |x| ≤ T
  · have := hC₀ x (abs_le.1 hx)
    rw [Real.norm_eq_abs] at this
    have := le_max_left C₀ |f 0|
    have := abs_nonneg x
    linarith
  · push Not at hx
    have h := hfar x hx.le
    have : |f x - f 0 - a * x| ≤ |f x - a * x| + |f 0| := by
      have : f x - f 0 - a * x = (f x - a * x) - f 0 := by ring
      rw [this]; exact abs_sub _ _
    have := le_max_right C₀ |f 0|
    linarith

/-- **Growth bound**: for every `ε > 0` there is `C ≥ 0` with
`P(∃ x, |f x - f 0 - a x| > C + |x|) ≤ ε` under the Brownian law with drift `a`. -/
theorem exists_growth_const {v : ℝ≥0} (hv : 0 < v) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ bmLaw v a (growthSet a C)ᶜ ≤ ENNReal.ofReal ε := by
  let s : ℕ → Set C(ℝ, ℝ) := fun k => (growthSet a k)ᶜ
  have hs : Antitone s := fun i j hij => compl_subset_compl.2
    (growthSet_mono a (by exact_mod_cast hij))
  have hnull : bmLaw v a (⋂ k, s k) = 0 := by
    have h1 := ae_bmLaw_hasSlope (m := a) hv
    have h2 : ∀ᵐ f ∂(bmLaw v a), HasSlope (reflectPath f) a := by
      have hmp : MeasurePreserving reflectPath (bmLaw v a) (bmLaw v a) :=
        ⟨measurable_reflectPath, map_reflectPath_bmLaw hv a⟩
      exact hmp.quasiMeasurePreserving.ae (ae_bmLaw_hasSlope hv)
    rw [← compl_compl (⋂ k, s k), ← mem_ae_iff]
    filter_upwards [h1, h2] with f hf1 hf2
    obtain ⟨C, hC⟩ := exists_mem_growthSet hf1 hf2
    obtain ⟨k, hk⟩ := exists_nat_ge C
    simp only [mem_compl_iff, mem_iInter, not_forall, not_not, s]
    exact ⟨k, growthSet_mono a hk hC⟩
  have ht := tendsto_measure_iInter_atTop (μ := bmLaw v a) (s := s)
    (fun k => (isClosed_growthSet a k).measurableSet.compl.nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨k, Nat.cast_nonneg k, hk⟩

end KPZIdentification.StationaryHorizon
