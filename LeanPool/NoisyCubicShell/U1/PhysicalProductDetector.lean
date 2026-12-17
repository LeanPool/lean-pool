/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.DetectorHoeffding
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Physical Product Detector -/

@[expose] public section

namespace U1.OpenFace
open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- The original detector sign, with Boolean true indicating a flip. -/
def physicalNoiseSign (e : Bool) : ℝ :=
  if e then -1 else 1

/-- Single-detector law in the manuscript's bias convention. -/
def physicalNoiseAtom (δ : ℝ) (e : Bool) : ℝ :=
  (1 + δ * physicalNoiseSign e) / 2

theorem physicalNoiseAtom_nonneg (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (b : Bool) :
    0 ≤ physicalNoiseAtom δ b := by
  cases b <;> simp [physicalNoiseAtom, physicalNoiseSign] <;> linarith

theorem physicalNoiseAtom_total (δ : ℝ) : ∑ e : Bool, physicalNoiseAtom δ e = 1 :=
  by
  simp [physicalNoiseAtom, physicalNoiseSign]
  ring

theorem physicalNoiseAtom_first (δ : ℝ) :
    ∑ e : Bool, physicalNoiseAtom δ e * physicalNoiseSign e = δ :=
  by
  simp [physicalNoiseAtom, physicalNoiseSign]
  ring

/-- The signed law carried by the original physical detector atom. -/
def physicalDetectorPMF (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun e => ENNReal.ofReal (physicalNoiseAtom δ e))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => physicalNoiseAtom_nonneg δ h₀ h₁ e),
        physicalNoiseAtom_total, ENNReal.ofReal_one])

/-- Parallel independent detectors with deterministic thermal signs frozen before
taking the probability. The resulting law is the product of the original
atom weights, not an externally supplied measure satisfying abstract moments. -/
theorem finite_physical_detector_contest {W : Type*} [Fintype W] [DecidableEq W]
    (s : Finset W) (hs : s.Nonempty) (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (bad : W → Bool)
    (hGood : 4 * (s.filter (fun i => bad i = true)).card ≤ s.card) :
    (∑ w : W → Bool,
        if (∑ i ∈ s, physicalNoiseSign (bad i) * physicalNoiseSign (w i)) ≤ 0 then
          (∏ i, physicalNoiseAtom δ (w i))
        else 0) ≤
      Real.exp (-δ ^ 2 * (s.card : ℝ) / 8) :=
  by
  classical
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let p := physicalDetectorPMF δ h₀ h₁
  let m (i : W) := p.toMeasure
  let μ := Measure.pi m
  let x (i : W) (e : Bool) := physicalNoiseSign (bad i) * physicalNoiseSign e
  let X (i : W) (v : W → Bool) := x i (v i)
  have hmx (i : W) : Measurable (x i) := fun _ _ => trivial
  have hmeas (i : W) : Measurable (X i) := (hmx i).comp (measurable_pi_apply i)
  have hIndep : iIndepFun X μ :=
    iIndepFun_pi (μ := m) (X := x) (fun i => (hmx i).aemeasurable)
  have hb (i : W) : ∀ᵐ v ∂μ, X i v ∈ Set.Icc (-1 : ℝ) 1 :=
    by
    apply Eventually.of_forall
    intro v
    unfold X x
    cases bad i <;> cases v i <;> norm_num [physicalNoiseSign]
  have hE (i : W) (_ : i ∈ s) : (∫ v, X i v ∂μ) = if bad i then -δ else δ :=
    by
    change ∫ v, x i (Function.eval i v) ∂Measure.pi m = _
    have he := measurePreserving_eval m i
    have hInt : AEStronglyMeasurable (x i) (Measure.map (Function.eval i) (Measure.pi m)) :=
      (hmx i).aestronglyMeasurable
    rw [← integral_map he.measurable.aemeasurable hInt, he.map_eq]
    change ∫ e, x i e ∂p.toMeasure = _
    rw [PMF.integral_eq_sum]
    have h (a : Bool) : (p a).toReal = physicalNoiseAtom δ a :=
      by
      change (ENNReal.ofReal (physicalNoiseAtom δ a)).toReal = _
      exact ENNReal.toReal_ofReal (physicalNoiseAtom_nonneg δ h₀ h₁ a)
    simp only [h, smul_eq_mul, x]
    have he (a : Bool) :
      physicalNoiseAtom δ a * (physicalNoiseSign (bad i) * physicalNoiseSign a) =
        physicalNoiseSign (bad i) * (physicalNoiseAtom δ a * physicalNoiseSign a) :=
      by ring
    simp_rw [he]
    rw [← mul_sum, physicalNoiseAtom_first]
    cases bad i <;> simp [physicalNoiseSign]
  have hTail := good_heat_detector_contest μ X hmeas hIndep hb s hs δ h₀ bad hGood hE
  let E : Finset (W → Bool) := univ.filter (fun v => (∑ i ∈ s, X i v) ≤ 0)
  have hCast : (↑E : Set (W → Bool)) = {v | (∑ i ∈ s, X i v) ≤ 0} := by ext v; simp [E]
  rw [← hCast, ← sum_measureReal_singleton] at hTail
  have hm (v : W → Bool) : μ.real { v } = ∏ i, physicalNoiseAtom δ (v i) :=
    by
    rw [measureReal_def, Measure.pi_singleton]
    simp only [m, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.toReal_prod]
    apply prod_congr rfl
    intro i _
    exact ENNReal.toReal_ofReal (physicalNoiseAtom_nonneg δ h₀ h₁ _)
  simp_rw [hm] at hTail
  rw [← sum_filter]
  exact hTail

end
end U1.OpenFace
