/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30GibbsNormalization

/-! Exact scalar Gibbs densities and their unit-mass centering. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright initialDark initialMerge)

/-- Unnormalized observed exponential tilt at the actual scalar readout. -/
def scalarNumerator (G : PairGraph) (α κ T u y : ℝ) : ℝ :=
  ∫ x, Real.exp (-u*Call36.staticQuartic T x) ∂scalarKernel G α κ T y

/-- Actual normalized static observed density on the common harmonic Gaussian. -/
def scalarDensity (G : PairGraph) (α κ T u y : ℝ) : ℝ :=
  scalarNumerator G α κ T u y / gibbsDenominator G α κ T u

private theorem staticQuartic_nonneg {T : ℝ} (hT : 0 < T) (x : Site → ℝ) :
    0 ≤ Call36.staticQuartic T x := by
  unfold Call36.staticQuartic
  positivity

private theorem tiltIntegrable {ν : Measure (Site → ℝ)} [IsFiniteMeasure ν]
    {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) :
    Integrable (fun x ↦ Real.exp (-u*Call36.staticQuartic T x)) ν := by
  have hm : Measurable (fun x : Site → ℝ ↦ Real.exp (-u*Call36.staticQuartic T x)) := by
    unfold Call36.staticQuartic
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hu) (staticQuartic_nonneg hT x)

/-- The actual scalar Gibbs denominator is positive on the right physical
coupling interval. A reciprocal-density moment is not required. -/
theorem gibbsDenominator_pos (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    0 < gibbsDenominator G α κ T u := by
  let _ : IsProbabilityMeasure (initialReference G α κ T) :=
    initial_reference_isProbability G hα hκ hT
  unfold gibbsDenominator
  exact integral_exp_pos (tiltIntegrable hT hu)

/-- Exact normalized density formula for the literal static observed law. -/
theorem scalarDensity_exact (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    (gibbsMeasure (fun _ ↦ u) 0 (pairStiffness G α κ) T).map initialBright =
      (observedReference G α κ T).withDensity
        (fun y ↦ ENNReal.ofReal (scalarDensity G α κ T u y)) := by
  let _ : IsProbabilityMeasure (initialReference G α κ T) :=
    initial_reference_isProbability G hα hκ hT
  let Γ := pairSimpleGraph G
  let M := RootDensity.harmonicGraphMatrix Γ α κ
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 M T) := by
    simpa only [M, Γ, initialReference, pairStiffness_eq_harmonicGraphMatrix] using
      initial_reference_isProbability G hα hκ hT
  have hTilt := RootDensity.static_graph_observed_tilt Γ hα hκ hT hu
  dsimp only at hTilt
  have hMat : pairStiffness G α κ = RootDensity.harmonicGraphMatrix Γ α κ :=
    pairStiffness_eq_harmonicGraphMatrix G α κ
  rw [← hMat] at hTilt
  rw [hTilt]
  apply congrArg (fun f : ℝ → ℝ≥0∞ ↦ (observedReference G α κ T).withDensity f)
  funext y
  let D := (initialReference G α κ T).map initialDark
  let V (x : Site → ℝ) := Real.exp (-u*Call36.staticQuartic T x)
  let d := gibbsDenominator G α κ T u
  have hM : Measurable (initialMerge (ι:=Site) y) := by
    unfold initialMerge
    fun_prop
  have hV : Measurable V := by
    unfold V Call36.staticQuartic
    fun_prop
  have hd := gibbsDenominator_pos G hα hκ hT hu
  have hratio : gibbsNormalizer 0 0 (pairStiffness G α κ) T /
      gibbsNormalizer (fun _ ↦ u) 0 (pairStiffness G α κ) T = d⁻¹ := by
    change _ = (gibbsDenominator G α κ T u)⁻¹
    rw [gibbsDenominator_eq_partition_ratio G hα hκ hT u]
    exact (inv_div _ _).symm
  have hN : (∫ z, V (initialMerge y z) ∂D) = scalarNumerator G α κ T u y := by
    unfold scalarNumerator scalarKernel
    rw [initialShiftedKernel_apply, integral_map hM.aemeasurable hV.aestronglyMeasurable]
  have hF : Integrable (fun z ↦ d⁻¹*V (initialMerge y z)) D := by
    have hI : Integrable V (D.map (initialMerge y)) := tiltIntegrable hT hu
    exact ((integrable_map_measure hV.aestronglyMeasurable hM.aemeasurable).1 hI).const_mul _
  have hn : ∀ z, 0 ≤ d⁻¹*V (initialMerge y z) :=
    fun z ↦ mul_nonneg (inv_nonneg.2 hd.le) (Real.exp_pos _).le
  simp_rw [hratio, show ∀ z, Real.exp (-(u * ∑ i, initialMerge y z i ^ 4) / (4*T)) =
    V (initialMerge y z) by intro z; unfold V Call36.staticQuartic; congr 1; ring]
  change (∫⁻ z, ENNReal.ofReal (d⁻¹*V (initialMerge y z)) ∂D) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hn),
    integral_const_mul, hN]
  simp [scalarDensity, d, div_eq_mul_inv, mul_comm]

/-- The actual graph-specific likelihood has unit mass under its common
unweighted Gaussian reference. -/
theorem scalarDensity_integral_one (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    (∫ y, scalarDensity G α κ T u y ∂observedReference G α κ T) = 1 := by
  let _ : IsProbabilityMeasure (initialReference G α κ T) :=
    initial_reference_isProbability G hα hκ hT
  let f (x : Site → ℝ) := Real.exp (-u*Call36.staticQuartic T x)
  have hm : Measurable f := by unfold f Call36.staticQuartic; fun_prop
  have hF : Integrable f (initialReference G α κ T) := tiltIntegrable hT hu
  have hi := (integrate_scalarKernel_eq_initial G hα hκ hT hm hF).2
  unfold scalarDensity
  rw [integral_div]
  change (∫ y, scalarNumerator G α κ T u y ∂observedReference G α κ T) /
    gibbsDenominator G α κ T u = 1
  rw [show (∫ y, scalarNumerator G α κ T u y ∂observedReference G α κ T) =
      gibbsDenominator G α κ T u from hi]
  exact div_self (gibbsDenominator_pos G hα hκ hT hu).ne'

end C173.StaticEq30
