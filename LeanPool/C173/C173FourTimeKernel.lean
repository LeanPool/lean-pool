/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonvanishing of the printed four-time kernel

Appendix E's ordered four-time kernel has a uniquely slow all-plus term.
Restrict to the equally spaced times `0,s,2s,3s`, translated into the
interior of any positive observation window. The leading exponential
and the real analytic identity principle show a nonzero kernel value.
-/

@[expose] public section

noncomputable section

namespace C173.SpringProfile

open Filter Set
open scoped Topology BigOperators

/-- A finite exponential sum with a nonzero uniquely slowest coefficient
cannot vanish throughout an open interval. -/
theorem exp_sum_nonzero_on_interval {ι : Type*} [Fintype ι]
    {weight slope : ι → ℝ} (i₀ : ι) (hw : weight i₀ ≠ 0)
    (hslow : ∀ i ≠ i₀, slope i₀ < slope i) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, (∑ i, weight i * Real.exp (-slope i * s)) ≠ 0 := by
  classical
  let f (s : ℝ) := ∑ i, weight i * Real.exp (-slope i * s)
  have hf : AnalyticOnNhd ℝ f univ := by
    intro s _
    dsimp only [f]
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  by_contra! hn
  have hloc : f =ᶠ[𝓝 ((a + b) / 2)] (0 : ℝ → ℝ) := by
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
    exact hn x hx
  have hz : f = 0 := hf.eq_of_eventuallyEq analyticOnNhd_const hloc
  let scale (s : ℝ) := ∑ i, weight i * Real.exp (-(slope i - slope i₀) * s)
  have hlim : Tendsto scale atTop (𝓝 (weight i₀)) := by
    have hi (i : ι) : Tendsto
        (fun s ↦ weight i * Real.exp (-(slope i - slope i₀) * s)) atTop
        (𝓝 (if i = i₀ then weight i₀ else 0)) := by
      by_cases h : i = i₀
      · subst i
        simp
      · have hgap : 0 < slope i - slope i₀ := sub_pos.mpr (hslow i h)
        have hs : Tendsto (fun s : ℝ ↦ (slope i - slope i₀) * s) atTop atTop :=
          (tendsto_const_mul_atTop_of_pos hgap).mpr tendsto_id
        simpa only [ite_eq_right h, Function.comp_apply, neg_mul, mul_zero] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul (weight i)
    simpa [scale] using tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦ hi i)
  have hscale : scale = 0 := by
    funext s
    have he : scale s = Real.exp (slope i₀ * s) * f s := by
      dsimp only [scale, f]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show -(slope i - slope i₀) * s = slope i₀ * s + (-slope i * s) by ring,
        Real.exp_add]
      ring
    simp [he, hz]
  exact hw (tendsto_nhds_unique hlim (by rw [hscale]; exact tendsto_const_nhds))

/-- Endpoints of the six edges in the all-bulk quartic term. -/
def edgeStart : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
/-- The second endpoint in the fixed enumerated list of K₄ edges. -/
def edgeEnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Gap in units of the equally spaced time increment. -/
def gap (e : Fin 6) : ℝ := (edgeEnd e).val - (edgeStart e).val

/-- Dark rates for the plus and minus branches. -/
def darkRate (α κ : ℝ) (minus : Bool) := if minus then α + 8 * κ else α + 4 * κ

/-- The exponent in the equally spaced specialization of the four-time kernel. -/
def fourTimeSlope (α κ : ℝ) (color : Fin 6 → Bool) : ℝ :=
  ∑ e, gap e * darkRate α κ (color e)

/-- The coefficient in (E8) for the exact unit-parameter illustration. -/
def unitCoefficient (color : Fin 6 → Bool) : ℝ :=
  (∏ e : Fin 6, (if color e then (-1 : ℝ) else 1) / (4 * darkRate 1 1 (color e))) *
    ∏ i : Fin 4, (1 + ∑ e : Fin 6,
      if edgeStart e = i ∨ edgeEnd e = i then darkRate 1 1 (color e) else 0)

private theorem gap_pos (e : Fin 6) : 0 < gap e := by
  fin_cases e <;> norm_num [gap, edgeStart, edgeEnd]

/-- The all-plus term is uniquely slow for any positive spring parameter. -/
theorem all_plus_slowest (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (color : Fin 6 → Bool) (hneq : color ≠ fun _ ↦ false) :
    fourTimeSlope α κ (fun _ ↦ false) < fourTimeSlope α κ color := by
  have he : ∃ e, color e = true := by
    by_contra! hn
    exact hneq (funext fun e ↦ Bool.eq_false_of_not_eq_true (hn e))
  obtain ⟨e, he⟩ := he
  apply Finset.sum_lt_sum
  · intro i _
    have hg := gap_pos i
    apply mul_le_mul_of_nonneg_left _ hg.le
    cases color i
    · rfl
    · simp [darkRate]
      linarith
  · refine ⟨e, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (gap_pos e)
    simp [he, darkRate]
    linarith

/-- In every nonempty positive-time window the exact unit-parameter kernel
is nonzero at a translated equally spaced quadruple. Choose an increment
smaller than one quarter of the window length to put all times in its interior. -/
theorem unit_four_time_kernel_nonzero {τ : ℝ} (hτ : 0 < τ) :
    ∃ s ∈ Ioo (0 : ℝ) (τ / 4),
      (∑ color : Fin 6 → Bool,
        unitCoefficient color * Real.exp (-fourTimeSlope 1 1 color * s)) ≠ 0 := by
  have hw : 0 < unitCoefficient (fun _ ↦ false) := by
    unfold unitCoefficient
    apply mul_pos
    · exact Finset.prod_pos fun _ _ ↦ by norm_num [darkRate]
    · apply Finset.prod_pos
      intro i _
      apply add_pos_of_pos_of_nonneg zero_lt_one
      apply Finset.sum_nonneg
      intro e _
      split <;> norm_num [darkRate]
  exact exp_sum_nonzero_on_interval (fun _ ↦ false) hw.ne'
    (all_plus_slowest 1 (by norm_num)) (by linarith)

end C173.SpringProfile
