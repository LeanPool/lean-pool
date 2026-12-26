/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.PositiveModes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The actual normalized arbitrary-gate overlap is exactly an
atomic mixture of probability laws with strictly positive
exponential rates. The weights are its true retained mass. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory Filter A62U12.Ideal A62U12.Flow U12B161 U12B169 U12B200 U12B197
open U12B179 U12B182
open A62U12.Path hiding flux density
open scoped ENNReal NNReal
noncomputable section





/-- Nonnegative exponential density with the supplied rate, evaluated at time `t`. -/
def expWeight (lam : ℝ) (t : ℝ) := ENNReal.ofReal (lam*Real.exp (-lam*t))

theorem exp_weight_meas (lam : ℝ) : Measurable (expWeight lam) :=
  (measurable_const.mul ((measurable_const.mul measurable_id).exp)).ennreal_ofReal

/-- Measure with the rate-dependent exponential density on strictly positive times. -/
def positiveExp (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (expWeight lam)

theorem positive_exp_apply (lam : ℝ) {D : Set ℝ} (mD : MeasurableSet D) :
    positiveExp lam D=∫⁻ t in D∩Ioi 0,expWeight lam t := by
  rw [positiveExp,withDensity_apply _ mD,Measure.restrict_restrict mD]

theorem positive_exp_probability (lam : ℝ) (hp : 0 < lam) : IsProbabilityMeasure
    (positiveExp lam) := by
  constructor
  rw [positive_exp_apply lam MeasurableSet.univ,univ_inter]
  simp only [expWeight,ENNReal.ofReal_mul hp.le]
  have mf : Measurable (fun t : ℝ=>ENNReal.ofReal (Real.exp (-lam*t))) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  rw [lintegral_const_mul _ mf,←ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0)
    (ae_of_all _ fun t=> (Real.exp_pos (-lam*t)).le)]
  have g : (∫ t : ℝ in Ioi 0,Real.exp (-lam*t))=lam⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hp)]
    simp [div_eq_mul_inv]
  rw [g,←ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne']
  simp

/-- Finite weighted mixture of positive-time exponential measures with component-specific rates. -/
def atomicExpMixture {I : Type*} [Fintype I] (weight lam : I → ℝ) : Measure ℝ :=
  ∑ i,ENNReal.ofReal (weight i) • positiveExp (lam i)

theorem atomic_exp_apply {I : Type*} [Fintype I] (weight lam : I → ℝ)
    {D : Set ℝ} (mD : MeasurableSet D) :
    atomicExpMixture weight lam D=
      ∫⁻ t in D∩Ioi 0,∑ i,ENNReal.ofReal (weight i)*expWeight (lam i) t := by
  unfold atomicExpMixture
  rw [_root_.sum_apply]
  simp_rw [_root_.smul_apply,smul_eq_mul,positive_exp_apply _ mD,←lintegral_const_mul _
    (exp_weight_meas _)]
  have m (i : I) : Measurable (fun t=>ENNReal.ofReal (weight i)*expWeight (lam i) t) :=
    measurable_const.mul (exp_weight_meas _)
  rw [←lintegral_finsetSum (Finset.univ : Finset I) (fun i _=>m i)]

theorem atomic_exp_total {I : Type*} [Fintype I] (weight lam : I → ℝ) (wn : ∀ i, 0 ≤ weight i)
    (lp : ∀ i, 0 < lam i) : atomicExpMixture weight lam univ=ENNReal.ofReal (∑ i,weight i) := by
  have e (i : I) : positiveExp (lam i) univ=1 :=
    (positive_exp_probability (lam i) (lp i)).measure_univ
  rw [atomicExpMixture,_root_.sum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _=>wn i)]
  simp only [_root_.smul_apply,smul_eq_mul,e,mul_one]

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
/-- The original arbitrary same-flank finite-machine spectral
theorem. This is an exact positive-rate exponential mixture of
the normalized physical microscopic overlap for every duration test. -/
theorem original_selected_exponential_mixture (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    ∃ weight lam : Inside (opp d) → ℝ,
      (∀ i, 0 ≤ weight i) ∧
        (∀ i, 0 < lam i) ∧
          (∑ i, weight i) ≤ 1 ∧
            gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k) =
              atomicExpMixture weight lam := by
  intro r
  let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
  obtain ⟨a, lam, an, lp, w⟩ := native_positive_center_modes C P law seed d hk r0 mG
  have rp : 0 < (r : ℝ) := r0
  let b (i : Inside (opp d)) := a i / ((r : ℝ) * lam i)
  have bn (i : Inside (opp d)) : 0 ≤ b i := div_nonneg (an i) (mul_nonneg rp.le (lp i).le)
  have E : H = atomicExpMixture b lam := by
    apply Measure.ext
    intro D mD
    have U :
      H D =
        ∫⁻ t in D ∩ Ioi (0 : ℝ),
          ENNReal.ofReal
            ((r : ℝ)⁻¹ * middleDensity C (opp d) (realFlankVector C d (2 * k - 1) G) t) :=
      native_normalized_center_density C P law seed d hk r0 mG mD
    change H D = _
    rw [U, atomic_exp_apply b lam mD]
    apply setLIntegral_congr_fun (mD.inter measurableSet_Ioi)
    intro t _
    change
      ENNReal.ofReal
          ((r : ℝ)⁻¹ * middleDensity C (opp d) (realFlankVector C d (2 * k - 1) G) t) =
        ∑ i, ENNReal.ofReal (b i) * expWeight (lam i) t
    rw [w t, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg
        (fun i _ =>
          mul_nonneg (inv_nonneg.mpr rp.le) (mul_nonneg (an i) (Real.exp_pos _).le))]
    apply Finset.sum_congr rfl
    intro i _
    rw [expWeight, ← ENNReal.ofReal_mul (bn i)]
    congr 1
    unfold b
    field_simp [(lp i).ne', rp.ne']
  have h := original_matched_selector_price C P law seed d k hk r0 mG
  have S : H univ ≤ 1 := (Measure.le_iff.mp h.2.1 univ MeasurableSet.univ).trans h.2.2.1
  rw [E, atomic_exp_total b lam bn lp] at S
  have b0 : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => bn i)
  have B : (∑ i, b i) ≤ 1 := by
    simpa only [ENNReal.toReal_ofReal b0, ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) S)
  exact ⟨b, lam, bn, lp, B, E⟩

end
end U12B203
