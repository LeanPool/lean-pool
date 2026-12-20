/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith

/-! # The positive integrated density clock of a continuous real flow -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace C201.AppendixB.SpeedChange

variable {Ω : Type*} [TopologicalSpace Ω]
variable (φ : Flow ℝ Ω) (ρ : Ω →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x)

/-- The accumulated physical time along the original orbit. -/
def clock (x : Ω) (s : ℝ) : ℝ :=
  ∫ r in 0..s, ρ (φ r x)

@[simp]
theorem clock_zero (x : Ω) : clock φ ρ x 0 = 0 := by simp [clock]

theorem clock_hasDerivAt (x : Ω) (s : ℝ) : HasDerivAt (clock φ ρ x) (ρ (φ s x)) s :=
  ((ρ.continuous.comp (φ.continuous continuous_id continuous_const)).integral_hasStrictDerivAt
      0 s).hasDerivAt

theorem continuous_clock_at_time (s : ℝ) : Continuous fun x => clock φ ρ x s := by
  apply
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x r =>
      ρ (φ r x))
  exact ρ.continuous.comp (φ.continuous continuous_snd continuous_fst)

theorem clock_add (x : Ω) (s r : ℝ) :
    clock φ ρ x (r + s) = clock φ ρ x s + clock φ ρ (φ s x) r := by
  have hc : Continuous fun u => ρ (φ u x) :=
    ρ.continuous.comp (φ.continuous continuous_id continuous_const)
  have hshift : clock φ ρ (φ s x) r = ∫ u in s..r + s, ρ (φ u x) := by
    unfold clock
    simp_rw [← φ.map_add]
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := r) (fun u => ρ (φ u x)) s)
  rw [hshift]
  exact
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
        (hc.intervalIntegrable s (r + s))).symm

include hm hρ in
theorem clock_strictMono (x : Ω) : StrictMono (clock φ ρ x) :=
  strictMono_of_deriv_pos fun s => by
    rw [(clock_hasDerivAt φ ρ x s).deriv]
    exact hm.trans_le (hρ _)

include hm hρ in
theorem clock_surjective (x : Ω) : Function.Surjective (clock φ ρ x) := by
  have hd (s : ℝ) : HasDerivAt (fun u => clock φ ρ x u - m * u) (ρ (φ s x) - m) s := by
    simpa using (clock_hasDerivAt φ ρ x s).fun_sub ((hasDerivAt_id s).const_mul m)
  have hmono :=
    monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
      (fun s => by rw [(hd s).deriv]; exact sub_nonneg.mpr (hρ _))
  have hc : Continuous (clock φ ρ x) :=
    continuous_iff_continuousAt.mpr fun s => (clock_hasDerivAt φ ρ x s).continuousAt
  intro t
  let B := |t| / m
  have hB : 0 ≤ B := div_nonneg (abs_nonneg t) hm.le
  have hmul : B * m = |t| := div_mul_cancel₀ _ hm.ne'
  have hl := hmono (show -B ≤ 0 by linarith)
  have hr := hmono hB
  simp only [clock_zero, mul_zero, sub_zero] at hl hr
  obtain ⟨u, _, hu⟩ :=
    intermediate_value_Icc (show -B ≤ B by linarith) hc.continuousOn
      (show t ∈ Icc (clock φ ρ x (-B)) (clock φ ρ x B) from
        ⟨by nlinarith [neg_abs_le t], by nlinarith [le_abs_self t]⟩)
  exact ⟨u, hu⟩

/-- The strictly increasing clock, with its genuine inverse at every real time. -/
def clockIso (x : Ω) : ℝ ≃o ℝ :=
  (clock_strictMono φ ρ hm hρ x).orderIsoOfSurjective _ (clock_surjective φ ρ hm hρ x)

@[simp]
theorem clockIso_apply (x : Ω) (s : ℝ) : clockIso φ ρ hm hρ x s = clock φ ρ x s :=
  rfl

theorem inverseClock_continuous :
    Continuous fun p : ℝ × Ω => (clockIso φ ρ hm hρ p.2).symm p.1 := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := (clockIso φ ρ hm hρ p.2).lt_symm_apply.mp ha
    have he :=
      (isOpen_lt ((continuous_clock_at_time φ ρ a).comp continuous_snd)
            (continuous_fst : Continuous (Prod.fst : ℝ × Ω → ℝ))).mem_nhds
        h
    exact Filter.Eventually.mono he fun q hq => (clockIso φ ρ hm hρ q.2).lt_symm_apply.mpr hq
  · intro a ha
    have h := (clockIso φ ρ hm hρ p.2).symm_apply_lt.mp ha
    have he :=
      (isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × Ω → ℝ))
            ((continuous_clock_at_time φ ρ a).comp continuous_snd)).mem_nhds
        h
    exact Filter.Eventually.mono he fun q hq => (clockIso φ ρ hm hρ q.2).symm_apply_lt.mpr hq

/-- Original orbit at the inverse integrated-density clock. -/
def changed (t : ℝ) (x : Ω) : Ω :=
  φ ((clockIso φ ρ hm hρ x).symm t) x

theorem changed_continuous : Continuous (Function.uncurry (changed φ ρ hm hρ)) :=
  φ.continuous (inverseClock_continuous φ ρ hm hρ) continuous_snd

@[simp]
theorem changed_clock (x : Ω) (s : ℝ) : changed φ ρ hm hρ (clock φ ρ x s) x = φ s x := by
  change φ ((clockIso φ ρ hm hρ x).symm (clockIso φ ρ hm hρ x s)) x = _
  rw [OrderIso.symm_apply_apply]

theorem changed_shift (x : Ω) (s t : ℝ) :
    changed φ ρ hm hρ t (φ s x) = changed φ ρ hm hρ (clock φ ρ x s + t) x := by
  let r := (clockIso φ ρ hm hρ (φ s x)).symm t
  have hr : clock φ ρ (φ s x) r = t := (clockIso φ ρ hm hρ (φ s x)).apply_symm_apply t
  rw [← hr, ← clock_add, changed_clock]
  rw [changed_clock, φ.map_add]

/-- The clock-changed maps form a continuous real flow. -/
def changedFlow : Flow ℝ Ω where
  toFun := changed φ ρ hm hρ
  cont' := changed_continuous φ ρ hm hρ
  map_zero'
    x := by simpa only [clock_zero, φ.map_zero_apply] using changed_clock φ ρ hm hρ x 0
  map_add' t s
    x := by
    let r := (clockIso φ ρ hm hρ x).symm s
    have hr : clock φ ρ x r = s := (clockIso φ ρ hm hρ x).apply_symm_apply s
    change changed φ ρ hm hρ (t + s) x = changed φ ρ hm hρ t (φ r x)
    rw [changed_shift, hr, add_comm]

end C201.AppendixB.SpeedChange
