/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30ScalarCoefficients
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Actual scalar Gibbs tilt, law, and Taylor-denominator centering. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators ProbabilityTheory

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright initialDark initialMerge harmonicGraphMatrix)

/-- The physical unweighted scalar observation measure at zero coupling. -/
def observedReference (G : PairGraph) (α κ T : ℝ) : Measure ℝ :=
  (initialReference G α κ T).map initialBright

/-- The spatial harmonic initial law uses the actual coercive regular graph. -/
theorem initial_reference_isProbability (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    IsProbabilityMeasure (initialReference G α κ T) := by
  unfold initialReference
  rw [pairStiffness_eq_harmonicGraphMatrix]
  let Γ := pairSimpleGraph G
  have h := RootDensity.harmonic_initial_readout_hasLaw
    (harmonicGraphMatrix Γ α κ) (a := α/2) (by positivity)
    hα hT (RootDensity.harmonicGraphMatrix_row Γ α κ)
    (RootDensity.harmonicGraphMatrix_symm Γ α κ)
    (RootDensity.harmonicGraphMatrix_coercive Γ α hκ)
  exact h.isProbabilityMeasure

/-- Both actual harmonic scalar references are the same physical Gaussian. -/
theorem observedReference_eq_gaussian (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    observedReference G α κ T =
      gaussianReal 0 (Real.toNNReal (16 * T/α)) := by
  let Γ := pairSimpleGraph G
  unfold observedReference initialReference
  rw [pairStiffness_eq_harmonicGraphMatrix]
  have h := RootDensity.harmonic_initial_readout_hasLaw
    (harmonicGraphMatrix Γ α κ) (a := α/2) (by positivity)
    hα hT (RootDensity.harmonicGraphMatrix_row Γ α κ)
    (RootDensity.harmonicGraphMatrix_symm Γ α κ)
    (RootDensity.harmonicGraphMatrix_coercive Γ α hκ)
  have hBright : (initialBright : (Site → ℝ) → ℝ) = ObservedWords.scalarReadout := by
    funext x
    rfl
  rw [hBright]
  simpa [Γ, Site] using h.map_eq

private theorem obs_meas : Measurable (initialBright : (Site → ℝ) → ℝ) := by
  unfold initialBright
  fun_prop

/-- The public canonical disintegration agrees with the verified spatial
shift, up to the actual harmonic observed null sets. -/
theorem scalarKernel_condDistrib (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    let _ : IsProbabilityMeasure (initialReference G α κ T) :=
      initial_reference_isProbability G hα hκ hT
    condDistrib id initialBright (initialReference G α κ T) =ᵐ[observedReference G α κ T]
      scalarKernel G α κ T := by
  let _ : IsProbabilityMeasure (initialReference G α κ T) :=
    initial_reference_isProbability G hα hκ hT
  change condDistrib id initialBright (initialReference G α κ T) =ᵐ[observedReference G α κ T]
    scalarKernel G α κ T
  refine initial_condDistrib_eq_shifted _ ?_
  have hh : IndepFun initialBright initialDark
      (gibbsMeasure 0 0 (harmonicGraphMatrix (pairSimpleGraph G) α κ) T) := by
    let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (harmonicGraphMatrix (pairSimpleGraph G)
      α κ) T) := by
      simpa only [initialReference, pairStiffness_eq_harmonicGraphMatrix] using
        initial_reference_isProbability G hα hκ hT
    exact RootDensity.harmonic_gibbs_initial_indep (pairSimpleGraph G) hα hκ hT
  simpa only [initialReference, pairStiffness_eq_harmonicGraphMatrix] using hh

/-- Averaging the actual conditional integrand yields its physical harmonic
expectation, so the Gibbs denominator and its Taylor coefficients cannot be
independently chosen. -/
theorem integrate_scalarKernel_eq_initial (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    {f : (Site → ℝ) → ℝ} (hf : Measurable f) (hFi : Integrable f (initialReference G α κ T)) :
    Integrable (fun y ↦ ∫ x, f x ∂scalarKernel G α κ T y) (observedReference G α κ T) ∧
    (∫ y, (∫ x, f x ∂scalarKernel G α κ T y) ∂observedReference G α κ T) =
      ∫ x, f x ∂initialReference G α κ T := by
  let Q := initialReference G α κ T
  let B : (Site → ℝ) → ℝ := initialBright
  let K := scalarKernel G α κ T
  let U (y : ℝ) := ∫ x, f x ∂K y
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let _ : IsFiniteKernel K := by
    change IsFiniteKernel (initialShiftedKernel (Q.map initialDark))
    unfold initialShiftedKernel
    infer_instance
  have hb : Measurable B := obs_meas
  have hk : condDistrib id B Q =ᵐ[Q.map B] K := scalarKernel_condDistrib G hα hκ hT
  have hComp : K ∘ₘ (Q.map B) = Q := by
    calc
      _ = condDistrib id B Q ∘ₘ (Q.map B) := Measure.comp_congr hk.symm
      _ = Q.map id := condDistrib_comp_map hb.aemeasurable measurable_id.aemeasurable
      _ = Q := Measure.map_id
  have hFK : Integrable f (K ∘ₘ (Q.map B)) := by
    rw [hComp]
    exact hFi
  have hU : StronglyMeasurable U := hf.stronglyMeasurable.integral_kernel
  have hUI : Integrable U (Q.map B) :=
    (Measure.integrable_integral_norm_of_integrable_comp hFK).mono'
      hU.aestronglyMeasurable (Eventually.of_forall fun y ↦ norm_integral_le_integral_norm _)
  have hp : Integrable (fun p : ℝ × (Site → ℝ) ↦ f p.2) ((Q.map B) ⊗ₘ K) :=
    (Measure.integrable_compProd_snd_iff hf.stronglyMeasurable.aestronglyMeasurable).2 hFK
  refine ⟨hUI, ?_⟩
  change (∫ y, U y ∂Q.map B) = ∫ x, f x ∂Q
  calc
    _ = ∫ p : ℝ × (Site → ℝ), f p.2 ∂(Q.map B ⊗ₘ K) :=
      (Measure.integral_compProd hp).symm
    _ = ∫ x, f x ∂Q := by
      rw [← integral_map measurable_snd.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
      change (∫ x, f x ∂((Q.map B) ⊗ₘ K).snd) = _
      rw [Measure.snd_compProd, hComp]

/-- Actual denominator of the static Gibbs tilt, in expectation form. -/
def gibbsDenominator (G : PairGraph) (α κ T u : ℝ) : ℝ :=
  ∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂initialReference G α κ T

/-- This is the exact Gibbs partition-function ratio, not its truncation. -/
theorem gibbsDenominator_eq_partition_ratio (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (u : ℝ) :
    gibbsDenominator G α κ T u =
      gibbsNormalizer (fun _ ↦ u) 0 (pairStiffness G α κ) T /
        gibbsNormalizer 0 0 (pairStiffness G α κ) T := by
  unfold gibbsDenominator initialReference Call36.staticQuartic
  rw [pairStiffness_eq_harmonicGraphMatrix]
  convert RootDensity.initial_gibbs_normalizer_expectation (a := α/2)
    (by positivity) hT u _ (RootDensity.harmonicGraphMatrix_coercive (pairSimpleGraph G) α
      hκ) using 2
  funext x
  congr 1
  ring

/-- The nth Taylor coefficient of the actual scalar normalization. -/
def denominatorJet (G : PairGraph) (α κ T : ℝ) (n : ℕ) : ℝ :=
  (((-1 : ℝ) ^ n)/(n.factorial : ℝ)) *
    ∫ x, (Call36.staticQuartic T x) ^ n ∂initialReference G α κ T

private theorem action_power_integrable (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (n : ℕ) :
    Integrable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x) ^ n)
      (initialReference G α κ T) := by
  change Integrable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x) ^ n)
    (gibbsMeasure 0 0 (pairStiffness G α κ) T)
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hK : (pairStiffness G α κ).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  have hz (x : Site → ℝ) : 0 ≤ Call36.staticQuartic T x := by
    unfold Call36.staticQuartic
    positivity
  by_cases hn : n = 0
  · subst n
    simp
  · have h := Call36.staticQuartic_memLp _ hK hT n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hz _)] using h.integrable_norm_pow hn

/-- Taylor coefficients of the actual denominator are the harmonic averages
of the literal conditional numerator coefficients. -/
theorem denominatorJet_integral_numeratorJet (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (n : ℕ) :
    Integrable (fun y ↦ numeratorJet G α κ T y n) (observedReference G α κ T) ∧
    denominatorJet G α κ T n =
      ∫ y, numeratorJet G α κ T y n ∂observedReference G α κ T := by
  have hm : Measurable (fun x : Site → ℝ ↦ (Call36.staticQuartic T x) ^ n) := by
    unfold Call36.staticQuartic
    fun_prop
  obtain ⟨hI, h⟩ := integrate_scalarKernel_eq_initial G hα hκ hT hm
    (action_power_integrable G hα hκ hT n)
  let c : ℝ := ((-1 : ℝ) ^ n)/(n.factorial : ℝ)
  refine ⟨hI.const_mul c, ?_⟩
  change (c * ∫ x, (Call36.staticQuartic T x) ^ n ∂initialReference G α κ T) =
    ∫ y, (c * ∫ x, (Call36.staticQuartic T x) ^ n ∂scalarKernel G α κ T y)
      ∂observedReference G α κ T
  rw [integral_const_mul, h]

end C173.StaticEq30
