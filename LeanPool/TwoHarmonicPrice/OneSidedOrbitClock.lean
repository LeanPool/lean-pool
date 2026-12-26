/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationarySpeedChange

/-! # The positive-density clock of a genuine one-sided flow -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction NNReal

namespace C201.AppendixB.SpeedChange.OneSided

variable {Ω : Type*} [TopologicalSpace Ω]
variable (φ : Flow ℝ≥0 Ω) (ρ : Ω →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x)

/-- Translation of a real parameter, holding the original state fixed. -/
def translation (Ω : Type*) [TopologicalSpace Ω] : Flow ℝ (ℝ × Ω)
    where
  toFun r p := (r + p.1, p.2)
  cont' :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  map_zero' p := by simp
  map_add' t s p := by simp [add_assoc]

/-- Evaluate a one-sided orbit, constantly extended to negative parameters. -/
def evaluation : C(ℝ × Ω, Ω) :=
  ⟨fun p => φ p.1.toNNReal p.2,
    φ.continuous (continuous_real_toNNReal.comp continuous_fst) continuous_snd⟩

/-- Evaluates the density on the one-sided orbit extended constantly to negative time. -/
abbrev liftedDensity :=
  ρ.compContinuous (evaluation φ)

/-- Integrates the lifted density to map elapsed orbit time to physical time. -/
abbrev liftedIso (p : ℝ × Ω) : ℝ ≃o ℝ :=
  SpeedChange.clockIso (translation Ω) (liftedDensity φ ρ) hm (fun q => hρ (evaluation φ q)) p

/-- Reparametrizes real translation by the inverse integrated lifted density. -/
abbrev liftedFlow : Flow ℝ (ℝ × Ω) :=
  SpeedChange.changedFlow (translation Ω) (liftedDensity φ ρ) hm
    (fun q => hρ (evaluation φ q))

@[simp]
theorem liftedIso_zero (p : ℝ × Ω) : liftedIso φ ρ hm hρ p 0 = 0 :=
  SpeedChange.clock_zero _ _ _

theorem liftedIso_apply (p : ℝ × Ω) (r : ℝ) :
    liftedIso φ ρ hm hρ p r = ∫ u in 0..r, ρ (φ (u + p.1).toNNReal p.2) :=
  rfl

theorem inv_nonneg (p : ℝ × Ω) (t : ℝ≥0) : 0 ≤ (liftedIso φ ρ hm hρ p).symm (t : ℝ) :=
  (liftedIso φ ρ hm hρ p).le_symm_apply.mpr (by simp)

/-- Starting at the future orbit point is exactly shifting the old clock integration bounds.
-/
theorem liftedIso_at_future (p : ℝ × Ω) (hp : 0 ≤ p.1) (r : ℝ) (hr : 0 ≤ r) :
    liftedIso φ ρ hm hρ p r = liftedIso φ ρ hm hρ (0, evaluation φ p) r := by
  rw [liftedIso_apply, liftedIso_apply]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu₀ := (uIcc_of_le hr ▸ hu : u ∈ Icc 0 r).1
  simp only [evaluation, ContinuousMap.coe_mk, add_zero, Real.toNNReal_add hu₀ hp, φ.map_add]

theorem inv_at_future (p : ℝ × Ω) (hp : 0 ≤ p.1) (t : ℝ≥0) :
    (liftedIso φ ρ hm hρ p).symm (t : ℝ) =
      (liftedIso φ ρ hm hρ (0, evaluation φ p)).symm (t : ℝ) := by
  apply (liftedIso φ ρ hm hρ p).injective
  rw [OrderIso.apply_symm_apply,
    liftedIso_at_future φ ρ hm hρ p hp _ (inv_nonneg φ ρ hm hρ (0, evaluation φ p) t),
    OrderIso.apply_symm_apply]

/-- The actual nonnegative inverse time used to evaluate the original one-sided flow. -/
def inverseTime (t : ℝ≥0) (x : Ω) : ℝ≥0 :=
  ⟨(liftedIso φ ρ hm hρ (0, x)).symm (t : ℝ), inv_nonneg φ ρ hm hρ (0, x) t⟩

theorem inverseTime_clock (t : ℝ≥0) (x : Ω) :
    (∫ r in 0..(inverseTime φ ρ hm hρ t x : ℝ), ρ (φ r.toNNReal x)) = (t : ℝ) := by
  change (∫ r in 0..(liftedIso φ ρ hm hρ (0, x)).symm (t : ℝ), ρ (φ r.toNNReal x)) = _
  simpa only [liftedIso_apply, add_zero] using
    (liftedIso φ ρ hm hρ (0, x)).apply_symm_apply (t : ℝ)

/-- Comparing the stopping time with an old-time threshold uses only that prefix of the orbit.
-/
theorem inverseTime_le_iff (t r : ℝ≥0) (x : Ω) :
    inverseTime φ ρ hm hρ t x ≤ r ↔ (t : ℝ) ≤ ∫ s in 0..(r : ℝ), ρ (φ s.toNNReal x) := by
  change (liftedIso φ ρ hm hρ (0, x)).symm (t : ℝ) ≤ (r : ℝ) ↔ _
  simpa only [liftedIso_apply, add_zero] using
    ((liftedIso φ ρ hm hρ (0, x)).symm_apply_le (x := (r : ℝ)) (y := (t : ℝ)))

theorem inverseTime_le_div (t : ℝ≥0) (x : Ω) :
    (inverseTime φ ρ hm hρ t x : ℝ) ≤ (t : ℝ) / m := by
  let a : ℝ := (inverseTime φ ρ hm hρ t x : ℝ)
  have ha : 0 ≤ a := (inverseTime φ ρ hm hρ t x).val_nonneg
  have hc : Continuous fun s : ℝ => ρ (φ s.toNNReal x) :=
    ρ.continuous.comp (φ.continuous continuous_real_toNNReal continuous_const)
  have H :=
    intervalIntegral.integral_mono_on (μ := volume) ha
      (continuous_const.intervalIntegrable 0 a) (hc.intervalIntegrable 0 a)
      (fun s _ => hρ (φ s.toNNReal x))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
  exact (le_div_iff₀ hm).mpr (H.trans_eq (inverseTime_clock φ ρ hm hρ t x))

theorem inverseTime_continuous :
    Continuous (fun z : ℝ≥0 × Ω => inverseTime φ ρ hm hρ z.1 z.2) := by
  have hp : Continuous fun z : ℝ≥0 × Ω => ((z.1 : ℝ), ((0 : ℝ), z.2)) :=
    (NNReal.continuous_coe.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)
  exact
    ((SpeedChange.inverseClock_continuous (translation Ω) (liftedDensity φ ρ) hm
              (fun q => hρ (evaluation φ q))).comp
          hp).subtype_mk
      _

theorem lift_evaluation (p : ℝ × Ω) (hp : 0 ≤ p.1) (t : ℝ≥0) :
    evaluation φ (liftedFlow φ ρ hm hρ (t : ℝ) p) =
      φ (inverseTime φ ρ hm hρ t (evaluation φ p)) (evaluation φ p) := by
  change φ (((liftedIso φ ρ hm hρ p).symm (t : ℝ)) + p.1).toNNReal p.2 = _
  rw [Real.toNNReal_add (inv_nonneg φ ρ hm hρ p t) hp, φ.map_add,
    inv_at_future φ ρ hm hρ p hp t]
  exact
    congrArg (fun q => φ q (evaluation φ p))
      (NNReal.eq (Real.coe_toNNReal _ (inv_nonneg φ ρ hm hρ (0, evaluation φ p) t)))

theorem liftedFlow_origin (x : Ω) (t : ℝ≥0) :
    evaluation φ (liftedFlow φ ρ hm hρ (t : ℝ) (0, x)) = φ (inverseTime φ ρ hm hρ t x) x := by
  simpa only [evaluation, ContinuousMap.coe_mk, Real.toNNReal_zero, φ.map_zero_apply] using
    lift_evaluation φ ρ hm hρ (0, x) (le_refl 0) t

/-- The nonnegative-time flow given by the original state at its positive inverse clock. -/
def changedFlow : Flow ℝ≥0 Ω
    where
  toFun t x := φ (inverseTime φ ρ hm hρ t x) x
  cont' := φ.continuous (inverseTime_continuous φ ρ hm hρ) continuous_snd
  map_zero'
    x := by
    rw [← liftedFlow_origin, NNReal.coe_zero, Flow.map_zero_apply]
    simp [evaluation, φ.map_zero_apply]
  map_add' t s
    x := by
    rw [← liftedFlow_origin φ ρ hm hρ x (t + s), NNReal.coe_add, Flow.map_add]
    have hp : 0 ≤ (liftedFlow φ ρ hm hρ (s : ℝ) (0, x)).1 := by
      change 0 ≤ (liftedIso φ ρ hm hρ (0, x)).symm (s : ℝ) + 0
      simpa only [add_zero] using inv_nonneg φ ρ hm hρ (0, x) s
    rw [lift_evaluation φ ρ hm hρ _ hp t, liftedFlow_origin]

@[simp]
theorem changedFlow_apply (t : ℝ≥0) (x : Ω) :
    changedFlow φ ρ hm hρ t x = φ (inverseTime φ ρ hm hρ t x) x :=
  rfl

end C201.AppendixB.SpeedChange.OneSided
