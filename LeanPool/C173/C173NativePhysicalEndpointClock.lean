/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeClockMixedEnvelope
public import LeanPool.C173.C173ObservedRootEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # The exact fixed-horizon endpoint-augmented energy clock -/
@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C173.Call47
open Pathwise RootDensity

/-- Unnormalized time measure with a unit atom at each physical endpoint
and Lebesgue mass on the actual interval. -/
def rawEndpointClock (H : ℝ≥0) : Measure (Horizon H) :=
  Measure.dirac (⟨0, le_rfl, H.coe_nonneg⟩ : Horizon H) +
    Measure.dirac (⟨H, H.coe_nonneg, le_rfl⟩ : Horizon H) +
    (volume.restrict (Ioc 0 (H : ℝ))).map (projIcc 0 (H : ℝ) H.coe_nonneg)

private theorem rawEndpointClock_mass (H : ℝ≥0) :
    rawEndpointClock H univ = ENNReal.ofReal ((H : ℝ) + 2) := by
  rw [rawEndpointClock, add_apply, add_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
    Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_add H.coe_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [add_comm]

/-- The normalized physical time clock; the endpoint weights are real
atoms, not point values silently discarded under Lebesgue integration. -/
def physicalEndpointClock (H : ℝ≥0) : Measure (Horizon H) :=
  (ENNReal.ofReal ((H : ℝ) + 2))⁻¹ • rawEndpointClock H

instance (H : ℝ≥0) : IsProbabilityMeasure (physicalEndpointClock H) := by
  constructor
  rw [physicalEndpointClock, smul_apply, smul_eq_mul, rawEndpointClock_mass]
  apply ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Exact evaluation of the physical clock: the closed-window endpoints
plus the original real time integral. -/
theorem physicalEndpointClock_integral (H : ℝ≥0) (f : C(Horizon H, ℝ)) :
    ((H : ℝ) + 2) * (∫ t, f t ∂physicalEndpointClock H) =
      f ⟨0, le_rfl, H.coe_nonneg⟩ + f ⟨H, H.coe_nonneg, le_rfl⟩ +
      ∫ t in 0..(H : ℝ), f (projIcc 0 (H : ℝ) H.coe_nonneg t) := by
  have hfinite : IsFiniteMeasure
      ((volume.restrict (Ioc 0 (H : ℝ))).map (projIcc 0 (H : ℝ) H.coe_nonneg)) := inferInstance
  have hf : Integrable f ((volume.restrict (Ioc 0 (H : ℝ))).map (projIcc 0 (H : ℝ) H.coe_nonneg)) :=
    (map_continuous f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h0 : Integrable f (Measure.dirac (⟨0, le_rfl, H.coe_nonneg⟩ : Horizon H)) :=
    integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (⟨H, H.coe_nonneg, le_rfl⟩ : Horizon H)) :=
    integrable_dirac (by simp)
  have hAll : (∫ t, f t ∂rawEndpointClock H) =
      f ⟨0, le_rfl, H.coe_nonneg⟩ + f ⟨H, H.coe_nonneg, le_rfl⟩ +
      ∫ t in 0..(H : ℝ), f (projIcc 0 (H : ℝ) H.coe_nonneg t) := by
    rw [rawEndpointClock, integral_add_measure (h0.add_measure h1) hf,
      integral_add_measure h0 h1, integral_dirac, integral_dirac,
      integral_map continuous_projIcc.measurable.aemeasurable (map_continuous
        f).aestronglyMeasurable,
      intervalIntegral.integral_of_le H.coe_nonneg]
  rw [physicalEndpointClock, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (H : ℝ) + 2), smul_eq_mul, hAll]
  have hm : 0 < (H : ℝ) + 2 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Exact endpoint-plus-time integrated physical squared radius to the
specified power (power one and three give (J_2) and (J_6)). -/
def physicalEnergyPower (H : ℝ≥0) (d : ℕ) (p : StatePath ι H) : ℝ :=
  radiusSq (p ⟨0, le_rfl, H.coe_nonneg⟩) ^ d +
    radiusSq (p ⟨H, H.coe_nonneg, le_rfl⟩) ^ d +
    ∫ t in 0..(H : ℝ), radiusSq (extendPath H.coe_nonneg p t) ^ d

private theorem physicalEnergyPower_eq_clock (H : ℝ≥0) (d : ℕ) (p : StatePath ι H) :
    ((H : ℝ) + 2) * (∫ t, radiusSq (p t) ^ d ∂physicalEndpointClock H) = physicalEnergyPower
      H d p := by
  have hc : Continuous (fun x : ι → ℝ ↦ radiusSq x) := by unfold radiusSq; fun_prop
  exact physicalEndpointClock_integral H ⟨_, (hc.comp (map_continuous p)).pow d⟩

/-- Actual endpoint and bulk majorant (e^{bJ_2}(1+J_6)^n) on the native
harmonic reference of Eq. (B5). Both endpoint coefficients are fixed at one. -/
theorem integrable_native_endpoint_root_envelope [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T b : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hb : 0 ≤ b) {H : ℝ≥0} (hH : 0 < H)
    (hsmall : 2 * (b * ((H : ℝ) + 2)) < α / (2 * T)) (n : ℕ)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    Integrable (fun p : StatePath ι H ↦ Real.exp (b * physicalEnergyPower H 1 p) *
      (1 + physicalEnergyPower H 3 p) ^ n) (P.map (path.stateSegment H)) := by
  let M : ℝ := (H : ℝ) + 2
  let clock := physicalEndpointClock H
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h := integrable_native_mixed_clock_envelope G hα hκ hT
    (mul_nonneg hb hM) hsmall hM n path hind hH (physicalEndpointClock H)
  have hEq (p : StatePath ι H) : (∫ t, 1 + M * radiusSq (p t) ^ 3 ∂clock) =
      1 + physicalEnergyPower H 3 p := by
    have hC : Continuous (fun t : Horizon H ↦ M * radiusSq (p t) ^ 3) := by
      have hc : Continuous (fun x : ι → ℝ ↦ radiusSq x) := by unfold radiusSq; fun_prop
      exact ((hc.comp (map_continuous p)).pow 3).const_mul M
    have hP : Integrable (fun t : Horizon H ↦ M * radiusSq (p t) ^ 3) clock :=
      hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const 1) hP, integral_const_mul]
    rw [show M * (∫ t, radiusSq (p t) ^ 3 ∂clock) = _ from physicalEnergyPower_eq_clock H 3 p]
    simp
  convert h using 1
  funext p
  have hExp : (b * M) * (∫ t, radiusSq (p t) ∂clock) = b * physicalEnergyPower H 1 p := by
    rw [mul_assoc]
    congr 1
    simpa only [pow_one] using physicalEnergyPower_eq_clock H 1 p
  rw [← hExp, ← hEq]

/-- Borel measurability of the exact endpoint-plus-time energy. -/
theorem measurable_physicalEnergyPower (H : ℝ≥0) (d : ℕ) :
    Measurable (physicalEnergyPower (ι := ι) H d) := by
  have hp : Continuous (fun x : ι → ℝ ↦ radiusSq x ^ d) := by unfold radiusSq; fun_prop
  have hJoint : Continuous (fun z : StatePath ι H × Horizon H ↦ radiusSq (z.1 z.2) ^ d) :=
    hp.comp continuous_eval
  have hg : Measurable (fun p : StatePath ι H ↦
      ∫ t, radiusSq (p t) ^ d ∂physicalEndpointClock H) :=
    (hJoint.stronglyMeasurable.integral_prod_right' (ν := physicalEndpointClock H)).measurable
  have he : physicalEnergyPower (ι := ι) H d =
      (fun p ↦ ((H : ℝ) + 2) * ∫ t, radiusSq (p t) ^ d ∂physicalEndpointClock H) :=
    funext fun p ↦ (physicalEnergyPower_eq_clock H d p).symm
  rw [he]
  exact hg.const_mul _

/-- The physical endpoint and bulk majorant is integrable through the fixed
harmonic observation kernel used by the observed native B5 identity. -/
theorem integrable_native_observed_endpoint_root_envelope [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T b : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hb : 0 ≤ b) {H : ℝ≥0} (hH : 0 < H)
    (hsmall : 2 * (b * ((H : ℝ) + 2)) < α / (2 * T)) (n : ℕ)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    Integrable (fun y ↦ ∫ p, Real.exp (b * physicalEnergyPower H 1 p) *
      (1 + physicalEnergyPower H 3 p) ^ n ∂condDistrib id obs μ y) (μ.map obs) := by
  apply integrable_observed_root_majorant
  · exact (Real.continuous_exp.measurable.comp ((measurable_physicalEnergyPower H
    1).const_mul b)).mul
      ((measurable_const.add (measurable_physicalEnergyPower H 3)).pow_const n)
  · exact integrable_native_endpoint_root_envelope G hα hκ hT hb hH hsmall n path hind

end C173.Call47
