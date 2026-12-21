/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.OneSidedStationarySpeedChange
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod

/-! Joint continuity after the physical change of clock and change of initial measure. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange SpeedChange.OneSided

variable {P Ω : Type*} [TopologicalSpace P] [TopologicalSpace Ω]

/-- A single continuous flow with all parameters frozen in the state. -/
def frozenFlow (φ : P → Flow ℝ≥0 Ω)
    (hc : Continuous (fun z : ℝ≥0 × P × Ω => φ z.2.1 z.1 z.2.2)) : Flow ℝ≥0 (P × Ω)
    where
  toFun t x := (x.1, φ x.1 t x.2)
  cont' := (continuous_fst.comp continuous_snd).prodMk hc
  map_zero' p := by simp
  map_add' t s p := by simp [Flow.map_add]

variable (φ : P → Flow ℝ≥0 Ω) (hc : Continuous (fun z : ℝ≥0 × P × Ω => φ z.2.1 z.1 z.2.2))
  (ρ : P × Ω →ᵇ ℝ) {lo : ℝ} (hl : 0 < lo) (hb : ∀ z, lo ≤ ρ z)

/-- Restricts the bounded continuous density to a fixed parameter. -/
def sliceDensity (p : P) : Ω →ᵇ ℝ :=
  ρ.compContinuous ⟨fun x => (p, x), continuous_const.prodMk continuous_id⟩

/-- Gives the operational time corresponding to the given physical time and sample. -/
def physicalTime (p : P) (t : ℝ≥0) (x : Ω) : ℝ≥0 :=
  inverseTime (φ p) (sliceDensity ρ p) hl (fun x => hb (p, x)) t x

include hc in
theorem physicalTime_continuous :
    Continuous (fun z : ℝ≥0 × P × Ω => physicalTime φ ρ hl hb z.2.1 z.1 z.2.2) := by
  have e :
    (fun z : ℝ≥0 × P × Ω => physicalTime φ ρ hl hb z.2.1 z.1 z.2.2) =
      (fun z => inverseTime (frozenFlow φ hc) ρ hl hb z.1 z.2) := by
    funext z
    apply le_antisymm
    · apply
        (inverseTime_le_iff (φ z.2.1) (sliceDensity ρ z.2.1) hl (fun x => hb (z.2.1, x)) z.1 _
            z.2.2).2
      exact (inverseTime_clock (frozenFlow φ hc) ρ hl hb z.1 z.2).symm.le
    · rw [inverseTime_le_iff]
      exact
        (inverseTime_clock (φ z.2.1) (sliceDensity ρ z.2.1) hl (fun x => hb (z.2.1, x)) z.1
            z.2.2).symm.le
  rw [e]
  exact inverseTime_continuous _ _ _ _

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ]

/-- Literal weighted law on the operational sample and independent exponential lag. -/
def physicalLaw (p : P) : Measure Ω :=
  μ.withDensity fun x => ENNReal.ofReal (ρ (p, x))

variable (hmass : ∀ p, (∫ x, ρ (p, x) ∂μ) = 1)

omit [SecondCountableTopology Ω] in
include hl hb hmass in
theorem physicalLaw_mass (p : P) : IsProbabilityMeasure (physicalLaw ρ μ p) := by
  constructor
  rw [physicalLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h :=
    ofReal_integral_eq_lintegral_ofReal (μ := μ) (f := fun x => ρ (p, x))
      ((sliceDensity ρ p).integrable μ) (ae_of_all μ fun x => (hl.trans_le (hb (p, x))).le)
  rw [← h, hmass p, ENNReal.ofReal_one]

include hmass in
theorem physicalLaw_stationary [HasOuterApproxClosed Ω]
    (hp : ∀ p t, MeasurePreserving (φ p t) μ μ) (p : P) (t : ℝ≥0) :
    MeasurePreserving (changedFlow (φ p) (sliceDensity ρ p) hl (fun x => hb (p, x)) t)
      (physicalLaw ρ μ p) (physicalLaw ρ μ p) := by
  let := physicalLaw_mass ρ hl hb μ hmass p
  have e : normalizedDensityMeasure (sliceDensity ρ p) μ = physicalLaw ρ μ p := by
    change ((physicalLaw ρ μ p) univ)⁻¹ • physicalLaw ρ μ p = _
    rw [measure_univ, inv_one, one_smul]
  rw [← e]
  exact measurePreserving_changedFlow _ _ _ _ _ (hp p) t

variable (Z : P → ℝ≥0 → Ω → ℝ)

/-- The actual real increment is observed at the inverse physical clock. -/
def physicalCos (n : ℕ) (p : P) (z : Ω × ℝ) : ℝ :=
  Real.cos (n * Z p (physicalTime φ ρ hl hb p z.2.toNNReal z.1) z.1)

/-- Averages the harmonic cosine at an independent rate-one exponential physical lag. -/
def physicalResponse (n : ℕ) (p : P) : ℝ :=
  ∫ z, physicalCos φ ρ hl hb Z n p z ∂(physicalLaw ρ μ p).prod (expMeasure 1)

omit [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem physicalResponse_integral (n : ℕ) (p : P) :
    physicalResponse φ ρ hl hb μ Z n p =
      ∫ z : Ω × ℝ, ρ (p, z.1) * physicalCos φ ρ hl hb Z n p z ∂μ.prod (expMeasure 1) := by
  have h : Measurable (fun x => ENNReal.ofReal (ρ (p, x))) :=
    (sliceDensity ρ p).continuous.measurable.ennreal_ofReal
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [physicalResponse, physicalLaw, prod_withDensity_left h]
  have E :=
    integral_withDensity_eq_integral_toReal_smul (μ := μ.prod (expMeasure 1)) (f := fun z =>
      ENNReal.ofReal (ρ (p, z.1))) (h.comp measurable_fst)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (physicalCos φ ρ hl hb Z n p)
  simpa only [ENNReal.toReal_ofReal ((hl.trans_le (hb _)).le), smul_eq_mul] using E

omit [SecondCountableTopology Ω] in
include hc in
theorem physicalResponse_continuous [FirstCountableTopology P]
    (hZ : Continuous (fun z : ℝ≥0 × P × Ω => Z z.2.1 z.1 z.2.2)) (n : ℕ) :
    Continuous (physicalResponse φ ρ hl hb μ Z n) := by
  let g (p : P) (z : Ω × ℝ) := ρ (p, z.1) * physicalCos φ ρ hl hb Z n p z
  have gcont : Continuous (Function.uncurry g) := by
    have a : Continuous (fun z : P × Ω × ℝ => (z.2.2.toNNReal, z.1, z.2.1)) := by fun_prop
    have t := (physicalTime_continuous φ hc ρ hl hb).comp a
    have b : Continuous (fun z : P × Ω × ℝ => (z.1, z.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have v := hZ.comp (t.prodMk b)
    exact (ρ.continuous.comp b).mul (Real.continuous_cos.comp (v.const_mul (n : ℝ)))
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [show physicalResponse φ ρ hl hb μ Z n = fun p => ∫ z, g p z ∂μ.prod (expMeasure 1) from
      funext (physicalResponse_integral φ ρ hl hb μ Z n)]
  refine
    continuous_of_dominated (bound := fun _ => ‖ρ‖)
      (fun p =>
        (gcont.comp (continuous_const (y := p) |>.prodMk continuous_id)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun z => ?_) (integrable_const _)
      (ae_of_all _ fun z => gcont.comp (continuous_id.prodMk (continuous_const (y := z))))
  change ‖ρ (p, z.1) * Real.cos _‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
  exact
    (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (ρ.norm_coe_le_norm _)

end C201.AppendixB.Selector
