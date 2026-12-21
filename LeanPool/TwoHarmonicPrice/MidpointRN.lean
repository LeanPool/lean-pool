/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointLaws
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential tilts from native Radon–Nikodym derivatives

Two equivalent probability measures supply their own geometric-mean carrier
and signed likelihood coordinate. The weights in the midpoint inequality can
then be evaluated directly under their native symmetric laws.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace C201.AppendixB

variable {α : Type*} [MeasurableSpace α]

/-- The geometric density relative to Q. -/
def midpointRNDensity (P Q : Measure α) : α → ℝ≥0∞ := fun x =>
  ENNReal.ofReal (Real.sqrt (P.rnDeriv Q x).toReal)

/-- The geometric-mean carrier, computed using Q as the dominating measure. -/
def midpointRNCarrier (P Q : Measure α) : Measure α :=
  Q.withDensity (midpointRNDensity P Q)

theorem measurable_midpointRNLog (P Q : Measure α) : Measurable (midpointRNLog P Q) :=
  (measurable_llr P Q).div_const 2

private theorem measurable_midpointRNDensity (P Q : Measure α) :
    Measurable (midpointRNDensity P Q) :=
  (Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv P Q).ennreal_toReal).ennreal_ofReal

/-- The carrier is finite, and the estimate uses only finiteness of the two laws. -/
theorem midpointRNCarrier_isFiniteMeasure (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : IsFiniteMeasure (midpointRNCarrier P Q) := by
  let r : α → ℝ := fun x => (P.rnDeriv Q x).toReal
  have hr : Integrable r Q :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P Q).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top P Q).ne
  have hBound : Integrable (fun x => (r x + 1) / 2) Q :=
    (hr.add (integrable_const 1)).div_const 2
  have hs : Integrable (fun x => Real.sqrt (r x)) Q := by
    refine
      hBound.mono'
        ((Real.continuous_sqrt.measurable.comp
            (Measure.measurable_rnDeriv P Q).ennreal_toReal).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hrx : 0 ≤ r x := ENNReal.toReal_nonneg
    nlinarith [Real.sq_sqrt hrx, sq_nonneg (Real.sqrt (r x) - 1)]
  refine isFiniteMeasure_withDensity ?_
  change (∫⁻ x, ENNReal.ofReal (Real.sqrt (r x)) ∂Q) ≠ ∞
  rw [←
    ofReal_integral_eq_lintegral_ofReal hs
      (Eventually.of_forall fun x => Real.sqrt_nonneg (r x))]
  exact ENNReal.ofReal_ne_top

private theorem midpointRN_density_products (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hQP : Q ≪ P) :
    ∀ᵐ x ∂Q,
      midpointRNDensity P Q x * ENNReal.ofReal (Real.exp (midpointRNLog P Q x)) =
          P.rnDeriv Q x ∧
        midpointRNDensity P Q x * ENNReal.ofReal (Real.exp (-midpointRNLog P Q x)) = 1 := by
  filter_upwards [Measure.rnDeriv_pos' hQP, Measure.rnDeriv_lt_top P Q] with x hpos htop
  let r := (P.rnDeriv Q x).toReal
  have hr : 0 < r := ENNReal.toReal_pos hpos.ne' htop.ne
  have he : Real.exp (midpointRNLog P Q x) = Real.sqrt r := by
    change Real.exp (Real.log r / 2) = Real.sqrt r
    rw [Real.exp_half, Real.exp_log hr]
  change
    ENNReal.ofReal (Real.sqrt r) * ENNReal.ofReal (Real.exp (midpointRNLog P Q x)) =
        P.rnDeriv Q x ∧
      ENNReal.ofReal (Real.sqrt r) * ENNReal.ofReal (Real.exp (-midpointRNLog P Q x)) = 1
  constructor
  · rw [he, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two, Real.sq_sqrt hr.le,
      ENNReal.ofReal_toReal htop.ne]
  · rw [Real.exp_neg, he, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', ENNReal.ofReal_one]

/-- The two supplied measures are exactly the opposite exponential tilts of
their geometric-mean carrier. -/
theorem midpointRN_tilts (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    midpointTilt (midpointRNCarrier P Q) (midpointRNLog P Q) = P ∧
      midpointTilt (midpointRNCarrier P Q) (fun x => -midpointRNLog P Q x) = Q := by
  have hN := measurable_midpointRNLog P Q
  have hp : Measurable (fun x => ENNReal.ofReal (Real.exp (midpointRNLog P Q x))) :=
    (Real.continuous_exp.measurable.comp hN).ennreal_ofReal
  have hn : Measurable (fun x => ENNReal.ofReal (Real.exp (-midpointRNLog P Q x))) :=
    (Real.continuous_exp.measurable.comp hN.neg).ennreal_ofReal
  have hd := measurable_midpointRNDensity P Q
  have hp_eq :
    (midpointRNDensity P Q * (fun x => ENNReal.ofReal (Real.exp (midpointRNLog P Q x)))) =ᵐ[Q]
      P.rnDeriv Q :=
    (midpointRN_density_products P Q hQP).mono fun _ hx => hx.1
  have hn_eq :
    (midpointRNDensity P Q *
        (fun x => ENNReal.ofReal (Real.exp (-midpointRNLog P Q x)))) =ᵐ[Q]
      (1 : α → ℝ≥0∞) :=
    (midpointRN_density_products P Q hQP).mono fun _ hx => hx.2
  constructor <;> unfold midpointTilt midpointRNCarrier
  · rw [← withDensity_mul _ hd hp, withDensity_congr_ae hp_eq,
      Measure.withDensity_rnDeriv_eq _ _ hPQ]
  · rw [← withDensity_mul _ hd hn, withDensity_congr_ae hn_eq, withDensity_one]

private theorem midpointTilt_normalized_exp (carrier : Measure α) (N : α → ℝ)
    (hN : Measurable N) (hProb : IsProbabilityMeasure (midpointTilt carrier N)) :
    Integrable (fun x => Real.exp (N x)) carrier ∧ (∫ x, Real.exp (N x) ∂carrier) = 1 := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (N x))) :=
    (Real.continuous_exp.measurable.comp hN).ennreal_ofReal
  have hmass : (∫⁻ x, ENNReal.ofReal (Real.exp (N x)) ∂carrier) = 1 := by
    simpa only [midpointTilt, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hProb.measure_univ
  have hi :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmass.trans_ne ENNReal.one_ne_top)
  have hI : Integrable (fun x => Real.exp (N x)) carrier := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hi
  have hnonneg (x : α) : 0 ≤ Real.exp (N x) := (Real.exp_pos _).le
  have hreal := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnonneg)
  rw [hmass] at hreal
  have ht := congrArg ENNReal.toReal hreal
  rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_one] at ht
  exact ⟨hI, ht⟩

/-- For equivalent probability laws, the native likelihood cosh and sinh
normalizations follow from the exact Radon–Nikodym representation. -/
theorem midpointRN_normalization (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    Integrable (fun x => Real.cosh (midpointRNLog P Q x)) (midpointRNCarrier P Q) ∧
      (∫ x, Real.cosh (midpointRNLog P Q x) ∂(midpointRNCarrier P Q)) = 1 ∧
        (∫ x, Real.sinh (midpointRNLog P Q x) ∂(midpointRNCarrier P Q)) = 0 := by
  let carrier := midpointRNCarrier P Q
  let N := midpointRNLog P Q
  change
    Integrable (fun x => Real.cosh (N x)) carrier ∧
      (∫ x, Real.cosh (N x) ∂carrier) = 1 ∧ (∫ x, Real.sinh (N x) ∂carrier) = 0
  have hN : Measurable N := measurable_midpointRNLog P Q
  obtain ⟨hp, hn⟩ := midpointRN_tilts P Q hPQ hQP
  have hProbP : IsProbabilityMeasure (midpointTilt carrier N) :=
    hp.symm ▸ inferInstanceAs (IsProbabilityMeasure P)
  have hProbQ : IsProbabilityMeasure (midpointTilt carrier (fun x => -N x)) :=
    hn.symm ▸ inferInstanceAs (IsProbabilityMeasure Q)
  obtain ⟨hiP, hI_P⟩ := midpointTilt_normalized_exp carrier N hN hProbP
  obtain ⟨hiQ, hI_Q⟩ :=
    midpointTilt_normalized_exp carrier (fun x => -N x)
      (show Measurable (fun x => -N x) from hN.neg) hProbQ
  have hsum : Integrable (fun x => Real.exp (N x) + Real.exp (-N x)) carrier := hiP.add hiQ
  constructor
  · rw [show (fun x => Real.cosh (N x)) = (fun x => (Real.exp (N x) + Real.exp (-N x)) / 2)
        from funext fun x => Real.cosh_eq (N x)]
    exact hsum.div_const 2
  constructor
  · simp only [Real.cosh_eq, integral_div, integral_add hiP hiQ, hI_P, hI_Q]
    norm_num
  · simp only [Real.sinh_eq, integral_div, integral_sub hiP hiQ, hI_P, hI_Q]
    norm_num

/-- The literal symmetric law of the supplied probability measures is the
midpoint mixture of the canonical carrier and signed coordinate. -/
theorem midpointRN_mixture (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    midpointMixture (midpointRNCarrier P Q) (midpointRNLog P Q) =
      ENNReal.ofReal (1 / 2 : ℝ) • (P + Q) := by
  obtain ⟨hp, hn⟩ := midpointRN_tilts P Q hPQ hQP
  rw [midpointMixture, hp, hn]

/-- The literal forward and reverse two-leg products have the expected
symmetric law with the signed future-minus-past half-log-likelihood. -/
theorem midpointRN_prod_mixture (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    midpointMixture ((midpointRNCarrier P Q).prod (midpointRNCarrier P Q))
        (fun p => midpointRNLog P Q p.2 - midpointRNLog P Q p.1) =
      ENNReal.ofReal (1 / 2 : ℝ) • (Q.prod P + P.prod Q) := by
  let carrier := midpointRNCarrier P Q
  let N := midpointRNLog P Q
  have : IsFiniteMeasure carrier := midpointRNCarrier_isFiniteMeasure P Q
  have hN : Measurable N := measurable_midpointRNLog P Q
  obtain ⟨hp, hn⟩ := midpointRN_tilts P Q hPQ hQP
  have hf := midpointTilt_prod carrier N hN
  have hr := midpointTilt_prod_reverse carrier N hN
  change midpointMixture (carrier.prod carrier) (fun p => N p.2 - N p.1) = _
  rw [midpointMixture, ← hf, ← hr]
  change
    ENNReal.ofReal (1 / 2 : ℝ) •
        ((midpointTilt (midpointRNCarrier P Q) (fun x => -midpointRNLog P Q x)).prod
            (midpointTilt (midpointRNCarrier P Q) (midpointRNLog P Q)) +
          (midpointTilt (midpointRNCarrier P Q) (midpointRNLog P Q)).prod
            (midpointTilt (midpointRNCarrier P Q) (fun x => -midpointRNLog P Q x))) =
      _
  rw [hp, hn]

/-- The actual native half-log-likelihood of the two oriented product laws
is the future-minus-past likelihood coordinate on their symmetric law. -/
theorem midpointRNLog_prod (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    midpointRNLog (Q.prod P) (P.prod Q) =ᵐ[ENNReal.ofReal (1 / 2 : ℝ) • (Q.prod P + P.prod Q)]
      fun p => midpointRNLog P Q p.2 - midpointRNLog P Q p.1 := by
  let carrier := midpointRNCarrier P Q
  let N := midpointRNLog P Q
  let D : α × α → ℝ := fun p => N p.2 - N p.1
  have : IsFiniteMeasure carrier := midpointRNCarrier_isFiniteMeasure P Q
  have hN : Measurable N := measurable_midpointRNLog P Q
  have hD : Measurable D := (hN.comp measurable_snd).sub (hN.comp measurable_fst)
  obtain ⟨hp, hn⟩ := midpointRN_tilts P Q hPQ hQP
  change midpointTilt carrier N = P at hp
  change midpointTilt carrier (fun x => -N x) = Q at hn
  have hPlus : midpointTilt (carrier.prod carrier) D = Q.prod P := by
    rw [← midpointTilt_prod carrier N hN, hp, hn]
  have hMinus : midpointTilt (carrier.prod carrier) (fun p => -D p) = P.prod Q := by
    rw [← midpointTilt_prod_reverse carrier N hN, hp, hn]
  let f : α × α → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (2 * D p))
  have hf : Measurable f :=
    (Real.continuous_exp.measurable.comp
        (show Measurable (fun p => 2 * D p) by fun_prop)).ennreal_ofReal
  have hm : Measurable (fun p => ENNReal.ofReal (Real.exp (-D p))) :=
    (Real.continuous_exp.measurable.comp
        (show Measurable (fun p => -D p) from hD.neg)).ennreal_ofReal
  have hTilt : (P.prod Q).withDensity f = Q.prod P := by
    rw [← hMinus, ← hPlus]
    unfold midpointTilt
    rw [← withDensity_mul _ hm hf]
    congr 1
    funext p
    change
      ENNReal.ofReal (Real.exp (-D p)) * ENNReal.ofReal (Real.exp (2 * D p)) =
        ENNReal.ofReal (Real.exp (D p))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    linarith
  have hDeriv := Measure.rnDeriv_withDensity (P.prod Q) hf
  rw [hTilt] at hDeriv
  have hRead : midpointRNLog (Q.prod P) (P.prod Q) =ᵐ[P.prod Q] D := by
    filter_upwards [hDeriv] with p hp'
    change Real.log (((Q.prod P).rnDeriv (P.prod Q) p).toReal) / 2 = D p
    rw [hp']
    change Real.log ((ENNReal.ofReal (Real.exp (2 * D p))).toReal) / 2 = D p
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    linarith
  have hAc : Q.prod P ≪ P.prod Q := hTilt ▸ withDensity_absolutelyContinuous _ _
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hAc.ae_le hRead, hRead⟩) _

/-- The midpoint inequality for arbitrary equivalent probability laws, with
the finite second moment taken under their literal symmetric observation law. -/
theorem midpointDoubling_nativeLaws (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (Z : α → ℝ) (hZ : Measurable Z)
    (hZ₂ : Integrable (fun x => Z x ^ 2) (ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) :
    (∫ p : α × α,
        midpointWeight (midpointRNLog P Q p.2 - midpointRNLog P Q p.1) *
          (Z p.2 - Z p.1) ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (Q.prod P + P.prod Q))) ≤
      2 *
          (∫ x,
            midpointWeight (midpointRNLog P Q x) *
              Z x ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) -
        2 *
          (∫ x,
              midpointWeight (midpointRNLog P Q x) *
                Z x ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ^
            2 := by
  let carrier := midpointRNCarrier P Q
  let N := midpointRNLog P Q
  have : IsFiniteMeasure carrier := midpointRNCarrier_isFiniteMeasure P Q
  have hN : Measurable N := measurable_midpointRNLog P Q
  obtain ⟨hC, hCnorm, hSnorm⟩ := midpointRN_normalization P Q hPQ hQP
  have hmix : midpointMixture carrier N = ENNReal.ofReal (1 / 2 : ℝ) • (P + Q) :=
    midpointRN_mixture P Q hPQ hQP
  rw [← hmix, midpointMixture_eq_withDensity _ _ hN] at hZ₂
  have hc : Measurable (fun x => ENNReal.ofReal (Real.cosh (N x))) :=
    (Real.continuous_cosh.measurable.comp hN).ennreal_ofReal
  have hZ₂' :=
    (integrable_withDensity_iff_integrable_smul' hc
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).1
      hZ₂
  have hZ₂_carrier : Integrable (fun x => Real.cosh (N x) * Z x ^ 2) carrier := by
    simpa only [ENNReal.toReal_ofReal (Real.cosh_pos _).le, smul_eq_mul] using hZ₂'
  have h := midpointDoubling_symmetricLaw carrier N Z hN hZ hC hCnorm hSnorm hZ₂_carrier
  change
    (∫ p : α × α,
        midpointWeight (N p.2 - N p.1) *
          (Z p.2 - Z p.1) ^
            2 ∂(midpointMixture (carrier.prod carrier) (fun p => N p.2 - N p.1))) ≤
      2 * (∫ x, midpointWeight (N x) * Z x ^ 2 ∂(midpointMixture carrier N)) -
        2 * (∫ x, midpointWeight (N x) * Z x ∂(midpointMixture carrier N)) ^ 2 at h
  rw [show
      midpointMixture (carrier.prod carrier) (fun p => N p.2 - N p.1) =
        ENNReal.ofReal (1 / 2 : ℝ) • (Q.prod P + P.prod Q)
      from midpointRN_prod_mixture P Q hPQ hQP,
    hmix] at h
  exact h

end C201.AppendixB
