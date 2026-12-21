/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.MidpointRN
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entropy of the actual symmetric observation law -/

@[expose] public section

noncomputable section

open Filter MeasureTheory InformationTheory
open scoped ENNReal

namespace C201.AppendixB

variable {X : Type*} [MeasurableSpace X]

private theorem midpoint_density_integral (μ : Measure X) (w f : X → ℝ) (hw : Measurable w)
    (hp : ∀ x, 0 ≤ w x) :
    (Integrable f (μ.withDensity (fun x => ENNReal.ofReal (w x))) ↔
        Integrable (fun x => w x * f x) μ) ∧
      (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (w x)))) = ∫ x, w x * f x ∂μ := by
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (g := f) hw.ennreal_ofReal ht)
  · simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht f)

private theorem midpoint_entropy_scalar (t : ℝ) :
    Real.cosh t * (2 * |t| * Real.tanh |t|) =
      (Real.exp t * (2 * t) + Real.exp (-t) * (-(2 * t))) / 2 := by
  have ha : |t| * Real.tanh |t| = t * Real.tanh t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.tanh_neg, neg_mul_neg]
  rw [mul_assoc 2, ha, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  field_simp [(Real.cosh_pos t).ne']
  ring

/-- The native half-log likelihood gives the average of the two directed relative entropies.
Both absolute continuities and integrability statements follow from finiteness of those entropies.
-/
theorem midpointRN_integrable_entropy_eq (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : klDiv P Q ≠ ⊤) (hQ : klDiv Q P ≠ ⊤) :
    Integrable (fun x => 2 * |midpointRNLog P Q x| * Real.tanh |midpointRNLog P Q x|)
        (ENNReal.ofReal (1 / 2 : ℝ) • (P + Q)) ∧
      (∫ x,
          2 * |midpointRNLog P Q x| *
            Real.tanh |midpointRNLog P Q x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) =
        ((klDiv P Q).toReal + (klDiv Q P).toReal) / 2 := by
  obtain ⟨hPQ, hfp⟩ := klDiv_ne_top_iff.mp hP
  obtain ⟨hQP, hfn⟩ := klDiv_ne_top_iff.mp hQ
  let μ := midpointRNCarrier P Q
  let N := midpointRNLog P Q
  let f := llr P Q
  let a := fun x => Real.exp (N x) * f x
  let b := fun x => Real.exp (-N x) * (-f x)
  let g := fun x => 2 * |N x| * Real.tanh |N x|
  have hN : Measurable N := measurable_midpointRNLog P Q
  have hsign : llr Q P =ᵐ[Q] fun x => -f x :=
    (neg_llr hQP).mono fun x hx => by
      change -llr Q P x = f x at hx
      linarith
  obtain ⟨h1, h2⟩ := midpointRN_tilts P Q hPQ hQP
  have h3 :=
    (midpointMixture_eq_withDensity μ N hN).symm.trans (midpointRN_mixture P Q hPQ hQP)
  change μ.withDensity (fun x => ENNReal.ofReal (Real.exp (N x))) = P at h1
  change μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-N x))) = Q at h2
  have hp :=
    midpoint_density_integral μ (fun x => Real.exp (N x)) f (Real.measurable_exp.comp hN)
      (fun _ => (Real.exp_pos _).le)
  have hn :=
    midpoint_density_integral μ (fun x => Real.exp (-N x)) (fun x => -f x)
      (Real.measurable_exp.comp hN.neg) (fun _ => (Real.exp_pos _).le)
  have hm :=
    midpoint_density_integral μ (fun x => Real.cosh (N x)) g
      (Real.continuous_cosh.measurable.comp hN) (fun _ => (Real.cosh_pos _).le)
  rw [h1] at hp
  rw [h2] at hn
  rw [h3] at hm
  have ha : Integrable a μ := hp.1.mp hfp
  have hb : Integrable b μ := hn.1.mp (hfn.congr hsign)
  have hweight : (fun x => Real.cosh (N x) * g x) = fun x => (a x + b x) / 2 := by
    funext x
    have hcoord : 2 * N x = f x := by
      change 2 * (llr P Q x / 2) = llr P Q x
      ring
    simpa only [g, a, b, hcoord] using midpoint_entropy_scalar (N x)
  rw [hweight] at hm
  refine ⟨hm.1.mpr ((ha.add hb).div_const 2), ?_⟩
  change (∫ x, g x ∂_) = _
  rw [hm.2, integral_div, integral_add ha hb, toReal_klDiv_of_measure_eq hPQ (by simp),
    toReal_klDiv_of_measure_eq hQP (by simp), integral_congr_ae hsign]
  rw [hp.2, hn.2]

/-- Two directed bounds control the posterior entropy under the symmetric law. -/
theorem midpointRN_entropy_le_budget (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {B : ℝ} (hB : 0 ≤ B) (hPQ : klDiv P Q ≤ ENNReal.ofReal B)
    (hQP : klDiv Q P ≤ ENNReal.ofReal B) :
    (∫ x,
        2 * |midpointRNLog P Q x| *
          Real.tanh |midpointRNLog P Q x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ≤
      B := by
  rw [(midpointRN_integrable_entropy_eq P Q ((hPQ.trans_lt ENNReal.ofReal_lt_top).ne)
        ((hQP.trans_lt ENNReal.ofReal_lt_top).ne)).2]
  linarith [ENNReal.toReal_le_of_le_ofReal hB hPQ, ENNReal.toReal_le_of_le_ofReal hB hQP]

/-- Mapping a law and its image back along the same measurable involution swaps both native
arguments of KL. This identity also covers infinite divergences. -/
theorem klDiv_involutive_reverse (P : Measure X) [IsProbabilityMeasure P] {R : X → X}
    (hR : Measurable R) (hI : Function.Involutive R) :
    klDiv (P.map R) P = klDiv P (P.map R) := by
  have h : (P.map R).map R = P := by rw [Measure.map_map hR hR, hI.comp_self, Measure.map_id]
  have h1 := klDiv_map_le P (P.map R) hR
  have h2 := klDiv_map_le (P.map R) P hR
  rw [h] at h1 h2
  exact le_antisymm h1 h2

/-- A single forward KL budget controls the symmetric-observation entropy for a reversal pair.
-/
theorem midpointRN_entropy_involutive_budget (P : Measure X) [IsProbabilityMeasure P]
    {R : X → X} (hR : Measurable R) (hI : Function.Involutive R) {B : ℝ} (hB : 0 ≤ B)
    (h : klDiv P (P.map R) ≤ ENNReal.ofReal B) :
    Integrable
        (fun x => 2 * |midpointRNLog P (P.map R) x| * Real.tanh |midpointRNLog P (P.map R) x|)
        (ENNReal.ofReal (1 / 2 : ℝ) • (P + P.map R)) ∧
      (∫ x,
          2 * |midpointRNLog P (P.map R) x| *
            Real.tanh
              |midpointRNLog P (P.map R) x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + P.map R))) ≤
        B := by
  have hr : klDiv (P.map R) P ≤ ENNReal.ofReal B :=
    (klDiv_involutive_reverse P hR hI).trans_le h
  exact
    ⟨(midpointRN_integrable_entropy_eq P (P.map R) (h.trans_lt ENNReal.ofReal_lt_top).ne
          (hr.trans_lt ENNReal.ofReal_lt_top).ne).1,
      midpointRN_entropy_le_budget P (P.map R) hB h hr⟩

end C201.AppendixB
