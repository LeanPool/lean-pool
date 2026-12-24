/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.PhysicalExpCorrelation

/-! # The density-weighted initial draw and the physical correlation -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.PhysicalExp

/-- The actual representative of density `ρ/L` on one period. -/
def initialLaw (L : ℝ) (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 L)).withDensity (fun y => ENNReal.ofReal (ρ y / L))

theorem initialLaw_integral {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ} (ρc : Continuous ρ)
    (ρ0 : ∀ y, 0 ≤ ρ y) (f : ℝ → ℝ) :
    (∫ y, f y ∂initialLaw L ρ) = (1 / L) * ∫ y in 0..L, ρ y * f y := by
  have wm : Measurable (fun y => ENNReal.ofReal (ρ y / L)) :=
    (ρc.measurable.div_const L).ennreal_ofReal
  rw [initialLaw,
    integral_withDensity_eq_integral_toReal_smul wm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hL.le, ← integral_const_mul]
  apply integral_congr_ae
  exact
    ae_of_all _ fun y => by
      change (ENNReal.ofReal (ρ y / L)).toReal • f y = (1 / L) * (ρ y * f y)
      rw [ENNReal.toReal_ofReal (div_nonneg (ρ0 y) hL.le), smul_eq_mul, div_eq_mul_inv,
        one_div]
      ring

theorem initialLaw_probability {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ} (ρc : Continuous ρ)
    (ρ0 : ∀ y, 0 ≤ ρ y) (hmass : (∫ y in 0..L, ρ y) = L) :
    IsProbabilityMeasure (initialLaw L ρ) := by
  let μ := volume.restrict (Ioc 0 L)
  let w (y : ℝ) := ρ y / L
  have wi : Integrable w μ := ((ρc.div_const L).intervalIntegrable 0 L).1
  have w0 : 0 ≤ᵐ[μ] w := ae_of_all _ fun y => div_nonneg (ρ0 y) hL.le
  refine ⟨?_⟩
  change (μ.withDensity (fun y => ENNReal.ofReal (w y))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ←
    ofReal_integral_eq_lintegral_ofReal wi w0]
  have read : (∫ y, w y ∂μ) = 1 := by
    change (∫ y in Ioc 0 L, ρ y / L) = 1
    rw [← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_div, hmass,
      div_self hL.ne']
  simp only [read, ENNReal.ofReal_one]

section Weighted

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable (W₁ : ℝ≥0 → Ω₁ → ℝ) (W₁c : ∀ ω, Continuous (W₁ · ω))
variable (W₂ : ℝ≥0 → Ω₂ → ℝ)
variable (m b eps : ℝ) (ρ : ℝ → ℝ) (ρc : Continuous ρ) {lo hi : ℝ}
variable (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x) (ρhi : ∀ x, ρ x ≤ hi)

/-- The original displacement with the actual initial-value coordinate. -/
def initialDisplacement (z : ℝ × Ω₁ × ℝ × Ω₂) : ℝ :=
  physicalDisplacement (CellKilling.position W₁ m b z.1)
    (CellKilling.continuous_position_sample W₁c m b z.1) ρ ρc lo_pos ρlo ρhi W₂ eps z.1 z.2

theorem initialDisplacement_measurable (W₁m : ∀ t, Measurable (W₁ t))
    (W₂m : ∀ t, Measurable (W₂ t)) (W₂c : ∀ ω, Continuous (W₂ · ω)) :
    Measurable (initialDisplacement W₁ W₁c W₂ m b eps ρ ρc lo_pos ρlo ρhi) := by
  let Y (t : ℝ) (p : ℝ × Ω₁) := CellKilling.position W₁ m b p.1 t p.2
  have Yc (p : ℝ × Ω₁) : Continuous (Y · p) :=
    CellKilling.continuous_position_sample W₁c m b p.1 p.2
  have Ym (t : ℝ) : Measurable (Y t) :=
    (measurable_fst.add measurable_const).add
      (measurable_const.mul ((W₁m t.toNNReal).comp measurable_snd))
  let rearrange (z : ℝ × Ω₁ × ℝ × Ω₂) : (ℝ × Ω₁) × ℝ × Ω₂ := ((z.1, z.2.1), z.2.2)
  have rm : Measurable rearrange :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have em :
    Measurable
      (fun z : ℝ × Ω₁ × ℝ × Ω₂ =>
        physicalDisplacement Y Yc ρ ρc lo_pos ρlo ρhi W₂ eps 0 (rearrange z) - z.1) :=
    ((physicalDisplacement_measurable Y Yc ρ ρc lo_pos ρlo ρhi W₂ eps 0 Ym W₂m W₂c).comp
          rm).sub
      measurable_fst
  convert em using 1
  funext z
  let s :=
    inverseDate (CellKilling.position W₁ m b z.1)
      (CellKilling.continuous_position_sample W₁c m b z.1) ρ ρc lo_pos ρlo ρhi z.2.1 z.2.2.1
  change
    ((Y s (z.1, z.2.1) - z.1) + Real.sqrt (2 * eps) * W₂ s.toNNReal z.2.2.2) =
      (Y s (z.1, z.2.1) - 0 + Real.sqrt (2 * eps) * W₂ s.toNNReal z.2.2.2) - z.1
  ring

variable (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)

/-- The literal four-factor experiment, drawing initial y, then independent
hidden Brownian, physical Exp(1) lag, and visible relative Brownian. -/
def initialPhysicalCorrelation (L : ℝ) (n : ℤ) : ℝ :=
  ∫ z,
    Real.cos
      ((n : ℝ) *
        initialDisplacement W₁ W₁c W₂ m b eps ρ ρc lo_pos ρlo ρhi
          z) ∂(initialLaw L ρ).prod (P₁.prod ((expMeasure 1).prod P₂))

theorem initialPhysicalCorrelation_readback [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (W₁m : ∀ t, Measurable (W₁ t)) (W₂m : ∀ t, Measurable (W₂ t))
    (W₂c : ∀ ω, Continuous (W₂ · ω)) {L : ℝ} (hL : 0 < L) (hmass : (∫ y in 0..L, ρ y) = L)
    (n : ℤ) (f : ℝ → ℂ)
    (hf :
      ∀ y,
        physicalCorrelation (CellKilling.position W₁ m b y)
            (CellKilling.continuous_position_sample W₁c m b y) ρ ρc lo_pos ρlo ρhi W₂ eps y P₁
            P₂ n =
          (f y * CellEnergy.phase n (-y)).re) :
    initialPhysicalCorrelation W₁ W₁c W₂ m b eps ρ ρc lo_pos ρlo ρhi P₁ P₂ L n =
      (1 / L) * ∫ y in 0..L, ρ y * (f y * CellEnergy.phase n (-y)).re := by
  have ρ0 (y : ℝ) : 0 ≤ ρ y := lo_pos.le.trans (ρlo y)
  let : IsProbabilityMeasure (initialLaw L ρ) := initialLaw_probability hL ρc ρ0 hmass
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let H (z : ℝ × Ω₁ × ℝ × Ω₂) :=
    Real.cos ((n : ℝ) * initialDisplacement W₁ W₁c W₂ m b eps ρ ρc lo_pos ρlo ρhi z)
  have hm : Measurable H :=
    Real.continuous_cos.measurable.comp
      (measurable_const.mul
        (initialDisplacement_measurable W₁ W₁c W₂ m b eps ρ ρc lo_pos ρlo ρhi W₁m W₂m W₂c))
  have hi : Integrable H ((initialLaw L ρ).prod (P₁.prod ((expMeasure 1).prod P₂))) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  unfold initialPhysicalCorrelation
  change (∫ z, H z ∂(initialLaw L ρ).prod (P₁.prod ((expMeasure 1).prod P₂))) = _
  rw [integral_prod H hi]
  have row (y : ℝ) :
    (∫ p, H (y, p) ∂P₁.prod ((expMeasure 1).prod P₂)) = (f y * CellEnergy.phase n (-y)).re :=
    hf y
  simp_rw [row]
  exact initialLaw_integral hL ρc ρ0 _

end Weighted
end C201.AppendixB.PhysicalExp
