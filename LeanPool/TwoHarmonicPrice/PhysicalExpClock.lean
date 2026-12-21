/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellKilledResolvent
public import LeanPool.TwoHarmonicPrice.OneSidedOrbitClock
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Exponential

/-! # The exact inverse clock and Exp(1) substitution along the original orbit -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal Topology MeasureTheory

namespace C201.AppendixB.PhysicalExp

section Clock

variable {Ω : Type*} (Y : ℝ → Ω → ℝ) (Yc : ∀ ω, Continuous (Y · ω))
variable (ρ : ℝ → ℝ) (ρc : Continuous ρ) {lo hi : ℝ}
variable (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x) (ρhi : ∀ x, ρ x ≤ hi)

/-- The bounded rate along an individual sample path. -/
abbrev pathDensity (ω : Ω) : (ℝ × Unit) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p : ℝ × Unit => ρ (Y p.1 ω))
    ((ρc.comp (Yc ω)).comp continuous_fst) hi
    (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lo_pos.le.trans (ρlo _))]
      exact ρhi _)

/-- The exact order isomorphism obtained from the existing positive-density
clock on translation of one real parameter. -/
def pathClock (ω : Ω) : ℝ ≃o ℝ :=
  SpeedChange.clockIso (SpeedChange.OneSided.translation Unit)
    (pathDensity Y Yc ρ ρc lo_pos ρlo ρhi ω) lo_pos (fun p => ρlo (Y p.1 ω)) (0, ())

theorem pathClock_apply (ω : Ω) (s : ℝ) :
    pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω s = CellKilling.clock Y ρ s ω := by
  change (∫ r in 0..s, ρ (Y (r + 0) ω)) = ∫ r in 0..s, ρ (Y r ω)
  apply intervalIntegral.integral_congr
  intro r _
  change ρ (Y (r + 0) ω) = ρ (Y r ω)
  rw [add_zero]

@[simp]
theorem pathClock_zero (ω : Ω) : pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω 0 = 0 := by
  rw [pathClock_apply, CellKilling.clock, intervalIntegral.integral_same]

/-- Read the original elapsed time corresponding to a physical elapsed date. -/
def inverseDate (ω : Ω) (h : ℝ) : ℝ :=
  (pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω).symm h

theorem inverseDate_prefix (ω : Ω) (h : ℝ) :
    CellKilling.clock Y ρ (inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω h) ω = h := by
  rw [← pathClock_apply Y Yc ρ ρc lo_pos ρlo ρhi, inverseDate, OrderIso.apply_symm_apply]

theorem inverseDate_nonneg (ω : Ω) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω h := by
  apply (pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω).le_symm_apply.mpr
  simpa only [pathClock_zero] using hh

theorem inverseDate_eq_of_prefix (ω : Ω) {s h : ℝ} (hs : CellKilling.clock Y ρ s ω = h) :
    inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω h = s := by
  apply (pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω).injective
  rw [inverseDate, OrderIso.apply_symm_apply, pathClock_apply, hs]

/-- For the same nonnegative orbit this inverse is the already checked inverse
of the one-sided flow. Disagreement at negative extended dates is immaterial. -/
theorem inverseDate_eq_oneSided {X : Type*} [TopologicalSpace X] (φ : Flow ℝ≥0 X) (d : X →ᵇ ℝ)
    {x : X} (dx : ∀ z, lo ≤ d z) (ω : Ω)
    (orb : ∀ r : ℝ, 0 ≤ r → d (φ r.toNNReal x) = ρ (Y r ω)) (h : ℝ≥0) :
    inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω (h : ℝ) =
      (SpeedChange.OneSided.inverseTime φ d lo_pos dx h x : ℝ) := by
  apply inverseDate_eq_of_prefix
  let s : ℝ := (SpeedChange.OneSided.inverseTime φ d lo_pos dx h x : ℝ)
  have hs : 0 ≤ s := (SpeedChange.OneSided.inverseTime φ d lo_pos dx h x).2
  change (∫ r in 0..s, ρ (Y r ω)) = (h : ℝ)
  rw [← SpeedChange.OneSided.inverseTime_clock φ d lo_pos dx h x]
  apply intervalIntegral.integral_congr
  intro r hr
  have hmem : r ∈ Icc 0 s := by simpa only [uIcc_of_le hs] using hr
  exact (orb r hmem.1).symm

theorem measurable_inverseDate [MeasurableSpace Ω] (Ym : ∀ t, Measurable (Y t)) :
    Measurable (fun p : ℝ × Ω => inverseDate Y Yc ρ ρc lo_pos ρlo ρhi p.2 p.1) := by
  apply measurable_of_Iic
  intro r
  have e :
    (fun p : ℝ × Ω => inverseDate Y Yc ρ ρc lo_pos ρlo ρhi p.2 p.1) ⁻¹' Iic r =
      {p | p.1 ≤ CellKilling.clock Y ρ r p.2} := by
    ext p
    exact
      ((pathClock Y Yc ρ ρc lo_pos ρlo ρhi p.2).symm_apply_le (x := r) (y := p.1)).trans
        (by rw [pathClock_apply]; rfl)
  rw [e]
  exact
    measurableSet_le measurable_fst
      ((CellKilling.measurable_clock_section Yc Ym ρc r).comp measurable_snd)

end Clock

/-- Exact density readback for Mathlib's Exp(1), using positive elapsed dates. -/
theorem integral_expOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ h, g h ∂expMeasure 1) = ∫ h in Ioi (0 : ℝ), Real.exp (-h) • g h := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hfin : ∀ᵐ h ∂(volume : Measure ℝ), exponentialPDF 1 h < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hd, integral_withDensity_eq_integral_toReal_smul hm hfin g, ←
    integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  exact
    ae_of_all _ fun h => by
      change
        (exponentialPDF 1 h).toReal • g h = (Ici 0).indicator (fun t => Real.exp (-t) • g t) h
      by_cases hh : 0 ≤ h
      · simp only [exponentialPDF_of_nonneg hh, indicator_of_mem (show h ∈ Ici 0 from hh),
          one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      · rw [exponentialPDF_of_neg (lt_of_not_ge hh), ENNReal.toReal_zero, zero_smul,
          indicator_of_notMem (show h ∉ Ici 0 from hh)]

/-- Apply the literal inverse of the integrated density to an independent
physical Exp(1) lag. The Jacobian is the original local density. -/
theorem integral_inverseDate_expOne {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℝ → Ω → ℝ) (Yc : ∀ ω, Continuous (Y · ω)) (ρ : ℝ → ℝ)
    (ρc : Continuous ρ) {lo hi : ℝ} (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x)
    (ρhi : ∀ x, ρ x ≤ hi) (ω : Ω) (g : ℝ → E) :
    (∫ h, g (inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω h) ∂expMeasure 1) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-CellKilling.clock Y ρ t ω) • (ρ (Y t ω) • g t) := by
  let A := pathClock Y Yc ρ ρc lo_pos ρlo ρhi ω
  have A0 : A 0 = 0 := pathClock_zero Y Yc ρ ρc lo_pos ρlo ρhi ω
  have image : A '' Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      change 0 < A s
      simpa only [A0] using A.strictMono (show 0 < s from hs)
    · intro hr
      have hr0 : 0 < r := hr
      refine
        ⟨A.symm r, A.lt_symm_apply.mpr (by simpa only [A0] using hr0), A.apply_symm_apply r⟩
  have dA (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt A (ρ (Y t ω)) (Ioi 0) t := by
    have e : (A : ℝ → ℝ) = fun s => CellKilling.clock Y ρ s ω :=
      funext (pathClock_apply Y Yc ρ ρc lo_pos ρlo ρhi ω)
    rw [e]
    exact (CellKilling.hasDerivAt_clock_sample Yc ρc t ω).hasDerivWithinAt
  rw [integral_expOne]
  have subst :=
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi dA
      (A.monotone.monotoneOn (Ioi 0)) (fun r => Real.exp (-r) • g (A.symm r))
  rw [image] at subst
  change (∫ h in Ioi (0 : ℝ), Real.exp (-h) • g (A.symm h)) = _
  rw [subst]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change
    ρ (Y t ω) • (Real.exp (-A t) • g (A.symm (A t))) =
      Real.exp (-CellKilling.clock Y ρ t ω) • (ρ (Y t ω) • g t)
  rw [OrderIso.symm_apply_apply, smul_comm]
  have ht : A t = CellKilling.clock Y ρ t ω := pathClock_apply Y Yc ρ ρc lo_pos ρlo ρhi ω t
  rw [ht]

end C201.AppendixB.PhysicalExp
