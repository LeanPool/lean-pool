/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30GibbsNormalization
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! One-sided Taylor bounds on the actual scalar conditional kernel and
on the actual stationary Gibbs denominator. No root limit is assumed. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright harmonicGraphMatrix)

private theorem staticStiffness_posDef (G : PairGraph) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) : (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

/-- The observed exponential and degree-four donor evaluated under the
literal shifted Gibbs kernel have a fifth-order discrepancy in every
positive integer Lp of the physical harmonic scalar readout. -/
theorem scalarKernel_taylor_error (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (p : ℕ) (hp : p ≠ 0) :
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u →
      MemLp (fun y ↦ (∫ x, Real.exp (-u*Call36.staticQuartic T x) ∂scalarKernel G α κ T y) -
        ∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y) p
        (observedReference G α κ T) ∧
      eLpNorm (fun y ↦ (∫ x, Real.exp (-u*Call36.staticQuartic T x) ∂scalarKernel G α κ T y) -
        ∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y) p
        (observedReference G α κ T) ≤ ENNReal.ofReal (u^5) * E := by
  let Q := initialReference G α κ T
  let K := scalarKernel G α κ T
  let B : (Site → ℝ) → ℝ := initialBright
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hk : condDistrib id B Q =ᵐ[Q.map B] K := scalarKernel_condDistrib G hα hκ hT
  obtain ⟨E,hE,herr⟩ := Call36.static_observed_donor_error (pairStiffness G α κ)
    (staticStiffness_posDef G hα hκ) hT p hp
  refine ⟨E,hE, ?_⟩
  intro u hu
  let F (x : Site → ℝ) := Real.exp (-u*Call36.staticQuartic T x)
  let J : (Site → ℝ) → ℝ := Call36.staticDonorJet T u
  let Actual (y : ℝ) := (∫ x, F x ∂K y) - ∫ x, J x ∂K y
  let Canonical (y : ℝ) :=
    (∫ x, F x ∂condDistrib id B Q y) - ∫ x, J x ∂condDistrib id B Q y
  have hc : eLpNorm Canonical p (Q.map B) ≤ ENNReal.ofReal (u^5)*E := herr u hu
  have hAE : Actual =ᵐ[Q.map B] Canonical := by
    filter_upwards [hk] with y hy
    change (∫ x, F x ∂K y) - (∫ x, J x ∂K y) =
      (∫ x, F x ∂condDistrib id B Q y) - (∫ x, J x ∂condDistrib id B Q y)
    rw [hy]
  have hb : eLpNorm Actual p (Q.map B) ≤ ENNReal.ofReal (u^5)*E := by
    rw [eLpNorm_congr_ae hAE]
    exact hc
  exact ⟨memLp_iff.2 (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)),hb⟩

/-- The fifth-order scalar donor bound for the actual Gibbs denominator.
The polynomial is the spatially integrated Call 36 donor, not an
independently supplied approximation. -/
theorem gibbsDenominator_taylor_error (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u →
      ‖gibbsDenominator G α κ T u -
        ∫ x, Call36.staticDonorJet T u x ∂initialReference G α κ T‖ ≤ u^5 * E.toReal := by
  let Q := initialReference G α κ T
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  obtain ⟨E,hE,herr⟩ := Call36.static_unnormalized_donor_error (pairStiffness G α κ)
    (staticStiffness_posDef G hα hκ) hT 1 (by decide)
  refine ⟨E,hE, ?_⟩
  intro u hu
  let F (x : Site → ℝ) := Real.exp (-u*Call36.staticQuartic T x)
  let J : (Site → ℝ) → ℝ := Call36.staticDonorJet T u
  let r (x : Site → ℝ) := F x-J x
  obtain ⟨hF,hJ,he⟩ := herr u hu
  rw [Nat.cast_one] at hF hJ he
  have hFi : Integrable F Q := memLp_one_iff_integrable.mp hF
  have hJi : Integrable J Q := memLp_one_iff_integrable.mp hJ
  have hri : Integrable r Q := hFi.sub hJi
  have he' : eLpNorm r 1 Q ≤ ENNReal.ofReal (u^5)*E := he
  change ‖(∫ x, F x ∂Q) - (∫ x, J x ∂Q)‖ ≤ _
  rw [← integral_sub hFi hJi]
  change ‖∫ x, r x ∂Q‖ ≤ _
  calc
    _ ≤ (∫⁻ x, ‖r x‖ₑ ∂Q).toReal := by
      simpa only [ofReal_norm] using (norm_integral_le_lintegral_norm (μ := Q) r)
    _ = (eLpNorm r 1 Q).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hri.aestronglyMeasurable]
    _ ≤ u^5 * E.toReal := by
      have hfin : ENNReal.ofReal (u^5)*E ≠ ∞ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE).ne
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hu _)] using
        ENNReal.toReal_mono hfin he'

/-- Exact relation between the two Taylor donor polynomials used in
the numerator and the denominator bounds. -/
theorem gibbsDonor_average (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (u : ℝ) (hu : 0 ≤ u) :
    (∫ y, (∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y)
      ∂observedReference G α κ T) =
    ∫ x, Call36.staticDonorJet T u x ∂initialReference G α κ T := by
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  obtain ⟨_,_,h⟩ := Call36.static_unnormalized_donor_error (pairStiffness G α κ)
    (staticStiffness_posDef G hα hκ) hT 1 (by decide)
  have hJ := (h u hu).2.1
  rw [Nat.cast_one] at hJ
  have hi : Integrable (Call36.staticDonorJet (ι := Site) T u) (initialReference G α κ T) :=
    memLp_one_iff_integrable.mp hJ
  have hm : Measurable (Call36.staticDonorJet (ι := Site) T u) := by
    unfold Call36.staticDonorJet Call36.fourthExpPolynomial Call36.staticQuartic
    fun_prop
  exact (integrate_scalarKernel_eq_initial G hα hκ hT hm hi).2

end C173.StaticEq30
