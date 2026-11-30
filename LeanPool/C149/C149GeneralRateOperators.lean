/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralOperatorDensity

/-! The printed matrix integrals B_i are joined to the existing literal native
physical output. No compatibility assumption is needed for the operator bounds
or frame independence; hence they apply in particular to every source tuple. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.GeneralRateOperators
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.GeneralOperatorDensity C149.GeneralRateProfile C149.GeneralActiveRates

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Equation Bi, label zero: the actual finite-threshold matrix Bochner integral. -/
def B0 (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) : Matrix H H ℂ :=
  ∫ t in 0..beta, labelDensity0 c
    (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))

/-- Equation Bi, label one, with the same upper endpoint beta. -/
def B1 (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) : Matrix H H ℂ :=
  ∫ t in 0..beta, labelDensity1 c
    (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))

theorem density0_integrable (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) :
    IntervalIntegrable (fun t => labelDensity0 c
      (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))) volume 0 beta :=
  matrix_finite_cut_integrable gamma0 gamma1
    (fun S => labelDensity0 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta

theorem density1_integrable (c beta : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (gamma0 gamma1 : H → ℝ) :
    IntervalIntegrable (fun t => labelDensity1 c
      (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t))) volume 0 beta :=
  matrix_finite_cut_integrable gamma0 gamma1
    (fun S => labelDensity1 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta

/-- A matrix interval integral preserves Loewner order on forward intervals. -/
theorem matrix_integral_mono (beta : ℝ) (hb : 0 ≤ beta)
    (f g : ℝ → Matrix H H ℂ)
    (hf : IntervalIntegrable f volume 0 beta) (hg : IntervalIntegrable g volume 0 beta)
    (h : ∀ t, f t ≤ g t) : (∫ t in 0..beta, f t)≤∫ t in 0..beta, g t := by
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
  exact MeasureTheory.integral_mono hf.1 hg.1 h

/-- The layer integral of the actual spectral cutoff projector is the full
rate generator. Zero rates and repeated eigenvalues are retained exactly. -/
theorem cutoff_projector_integral (beta : ℝ) (F : Matrix.unitaryGroup H ℂ)
    (gamma : H → ℝ) (hg : ∀ i, 0 ≤ gamma i) (hcap : ∀ i, gamma i ≤ beta) :
    (∫ t in 0..beta, cutFrame F (rateCut gamma t)*(cutFrame F (rateCut gamma t))ᴴ)=
      rateMatrix F gamma := by
  apply eq_of_real_trace_pairing
  intro C
  have hi := matrix_finite_cut_integrable gamma gamma
    (fun S => cutFrame F S.1*(cutFrame F S.1)ᴴ) 0 beta
  rw [tracePairing_integral C _ 0 beta hi]
  exact rate_input_integral gamma F C beta hg hcap

/-- Equation XY is literally the already accepted native physical objective.
This is valid for every complex comparison, not only diagonal or positive ones. -/
theorem physicalRateOutput_eq_trace_B (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ) :
    physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 =
      rTr (C0*B0 c beta F0 F1 gamma0 gamma1)+
      rTr (C1*B1 c beta F0 F1 gamma0 gamma1) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  simp_rw [comparisonMass_eq_traced_densities]
  have hi0 := finite_cut_integrable gamma0 gamma1
    (fun S => rTr (C0*labelDensity0 c (cutFrame F0 S.1) (cutFrame F1 S.2))) 0 beta
  have hi1 := finite_cut_integrable gamma0 gamma1
    (fun S => rTr (C1*labelDensity1 c (cutFrame F0 S.1) (cutFrame F1 S.2))) 0 beta
  rw [intervalIntegral.integral_add hi0 hi1]
  rw [← tracePairing_integral C0 _ 0 beta (density0_integrable c beta F0 F1 gamma0 gamma1),
      ← tracePairing_integral C1 _ 0 beta (density1_integrable c beta F0 F1 gamma0 gamma1)]
  rfl

/-- Matrix trace of the sum in the displayed source equation XY. -/
theorem physicalRateOutput_eq_trace_sum (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ) :
    physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 =
      rTr (C0*B0 c beta F0 F1 gamma0 gamma1+C1*B1 c beta F0 F1 gamma0 gamma1) := by
  rw [rTr_add]
  exact physicalRateOutput_eq_trace_B C0 C1 c beta hc hc1 F0 F1 gamma0 gamma1

/-- The first ambient operator depends only on the two actual generators. -/
theorem B0_eq_of_generators (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 E0 E1 : Matrix.unitaryGroup H ℂ) (g0 g1 e0 e1 : H → ℝ)
    (h0 : rateMatrix F0 g0 = rateMatrix E0 e0)
    (h1 : rateMatrix F1 g1 = rateMatrix E1 e1) :
    B0 c beta F0 F1 g0 g1=B0 c beta E0 E1 e0 e1 := by
  apply eq_of_real_trace_pairing
  intro C
  have hy := physicalRateOutput_eq_of_generators C 0 c beta hc hc1
    F0 F1 E0 E1 g0 g1 e0 e1 h0 h1
  rw [physicalRateOutput_eq_trace_B C 0 c beta hc hc1,
    physicalRateOutput_eq_trace_B C 0 c beta hc hc1] at hy
  simpa [rTr] using hy

/-- The second ambient operator has the same full operator independence,
including rotations of tied eigenspaces and arbitrary choices of zero modes. -/
theorem B1_eq_of_generators (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 E0 E1 : Matrix.unitaryGroup H ℂ) (g0 g1 e0 e1 : H → ℝ)
    (h0 : rateMatrix F0 g0 = rateMatrix E0 e0)
    (h1 : rateMatrix F1 g1 = rateMatrix E1 e1) :
    B1 c beta F0 F1 g0 g1=B1 c beta E0 E1 e0 e1 := by
  apply eq_of_real_trace_pairing
  intro C
  have hy := physicalRateOutput_eq_of_generators 0 C c beta hc hc1
    F0 F1 E0 E1 g0 g1 e0 e1 h0 h1
  rw [physicalRateOutput_eq_trace_B 0 C c beta hc hc1,
    physicalRateOutput_eq_trace_B 0 C c beta hc hc1] at hy
  simpa [rTr] using hy

/-- Equation Bbounds, for the actual finite nonnegative capped rate lists. -/
theorem B_bounds (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ beta) :
    (1-c^2) • rateMatrix F0 g0≤B0 c beta F0 F1 g0 g1 ∧
      B0 c beta F0 F1 g0 g1≤rateMatrix F0 g0 ∧
      (1-c^2) • rateMatrix F1 g1≤B1 c beta F0 F1 g0 g1 ∧
      B1 c beta F0 F1 g0 g1≤rateMatrix F1 g1 := by
  let P0 := fun t => cutFrame F0 (rateCut g0 t)*(cutFrame F0 (rateCut g0 t))ᴴ
  let P1 := fun t => cutFrame F1 (rateCut g1 t)*(cutFrame F1 (rateCut g1 t))ᴴ
  let D0 := fun t => labelDensity0 c (cutFrame F0 (rateCut g0 t)) (cutFrame F1 (rateCut g1 t))
  let D1 := fun t => labelDensity1 c (cutFrame F0 (rateCut g0 t)) (cutFrame F1 (rateCut g1 t))
  have hP0 : IntervalIntegrable P0 volume 0 beta :=
    matrix_finite_cut_integrable g0 g1 (fun S => cutFrame F0 S.1*(cutFrame F0 S.1)ᴴ) 0 beta
  have hP1 : IntervalIntegrable P1 volume 0 beta :=
    matrix_finite_cut_integrable g0 g1 (fun S => cutFrame F1 S.2*(cutFrame F1 S.2)ᴴ) 0 beta
  have hD0 : IntervalIntegrable D0 volume 0 beta := density0_integrable c beta F0 F1 g0 g1
  have hD1 : IntervalIntegrable D1 volume 0 beta := density1_integrable c beta F0 F1 g0 g1
  have hp0 : (∫ t in 0..beta, P0 t)=rateMatrix F0 g0 :=
    cutoff_projector_integral beta F0 g0 hg0 hcap0
  have hp1 : (∫ t in 0..beta, P1 t)=rateMatrix F1 g1 :=
    cutoff_projector_integral beta F1 g1 hg1 hcap1
  have hd (t : ℝ) : (1-c^2) • P0 t≤D0 t ∧ D0 t≤P0 t ∧
      (1-c^2) • P1 t≤D1 t ∧ D1 t≤P1 t :=
    labelDensity_bounds c hc hc1 _ _ (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)
  have lo0 := matrix_integral_mono beta hb (fun t => (1-c^2) • P0 t) D0
    (hP0.smul (1-c^2)) hD0 (fun t => (hd t).1)
  have hi0 := matrix_integral_mono beta hb D0 P0 hD0 hP0 (fun t => (hd t).2.1)
  have lo1 := matrix_integral_mono beta hb (fun t => (1-c^2) • P1 t) D1
    (hP1.smul (1-c^2)) hD1 (fun t => (hd t).2.2.1)
  have hi1 := matrix_integral_mono beta hb D1 P1 hD1 hP1 (fun t => (hd t).2.2.2)
  rw [intervalIntegral.integral_smul,hp0] at lo0
  rw [intervalIntegral.integral_smul,hp1] at lo1
  rw [hp0] at hi0
  rw [hp1] at hi1
  exact ⟨lo0,hi0,lo1,hi1⟩

/-- The displayed crossed caps G0≤beta I, G1≤alpha I, with alpha≤beta,
satisfy exactly the same bounds; no extra compatibility premise is needed. -/
theorem B_bounds_crossed_caps (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hb : 0 ≤ beta) (hab : alpha ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ alpha) :
    (1-c^2) • rateMatrix F0 g0≤B0 c beta F0 F1 g0 g1 ∧
      B0 c beta F0 F1 g0 g1≤rateMatrix F0 g0 ∧
      (1-c^2) • rateMatrix F1 g1≤B1 c beta F0 F1 g0 g1 ∧
      B1 c beta F0 F1 g0 g1≤rateMatrix F1 g1 :=
  B_bounds c beta hc hc1 hb F0 F1 g0 g1 hg0 hg1 hcap0 (fun i => (hcap1 i).trans hab)

end C149.GeneralRateOperators
