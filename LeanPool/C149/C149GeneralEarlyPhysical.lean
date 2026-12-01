/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyWitness
public import LeanPool.C149.C149GeneralEarlyIntegral
public import LeanPool.C149.C149GeneralRateProfile
public import LeanPool.C149.C149.DRE43RateSupport

/-!
Transfer of a scalar supporting line to the physical rate integral on its actual threshold
schedule.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralEarlyPhysical
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.ScalarSupportMax

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The same physical threshold schedule obeys every explicit scalar supporting
line. The only scalar bounds range over the printed one-variable angle interval. -/
theorem physical_rate_support
    (tau : Matrix k k ℂ) (p q scale c alpha beta lam bound : ℝ)
    (hTau : tau.IsHermitian) (hNorm : rTr tau = 1)
    (hp : 0 < p) (hq : 0 < q) (hscale : 0 < scale) (hsum : p + q = 1)
    (hlo : (q * scale) • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix k k ℂ))
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 < alpha) (hab : alpha < beta)
    (hbound : 0 ≤ bound)
    (hUnpaired : beta * max 0 (aValue c - lam) ≤ bound)
    (hSupport : ∀ z ∈ Set.Icc (4 * p * q) 1,
      alpha * max 0 (bValue c z - lam) * z +
        (beta - alpha) * max 0 (aValue c - lam) * C149.OnePlaneScalar.mPlus p q z ≤ bound)
    (E₀ E₁ : Matrix.unitaryGroup k ℂ) (gamma₀ gamma₁ : k → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ beta) (hcap₁ : ∀ i, gamma₁ i ≤ alpha)
    (hcompat : rateMatrix E₀ gamma₀ * tau * rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix k k ℂ) (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = tau) :
    physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁-
      lam*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁)≤bound := by
  let g : ℝ → ℝ := fun t => comparisonMass C₀ C₁ c
    (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
  let k : ℝ → ℝ := fun t => mass C₀ (cutFrame E₀ (rateCut gamma₀ t))
  let l : ℝ → ℝ := fun t => mass C₁ (cutFrame E₁ (rateCut gamma₁ t))
  have hg : ∀ u v, IntervalIntegrable g volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁
      (fun S => comparisonMass C₀ C₁ c (cutFrame E₀ S.1) (cutFrame E₁ S.2)) u v
  have hk : ∀ u v, IntervalIntegrable k volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₀ (cutFrame E₀ S.1)) u v
  have hl : ∀ u v, IntervalIntegrable l volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₁ (cutFrame E₁ S.2)) u v
  have hUnL : max 0 (alpha*(aValue c-lam)+(beta-alpha)*max 0 (aValue c-lam))≤bound := by
    apply max_le hbound
    have hh := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (aValue c-lam)) halpha.le
    nlinarith
  have hUnR : max 0 (alpha*(aValue c-lam))≤bound := by
    apply max_le hbound
    have hh := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (aValue c-lam)) halpha.le
    have hh2 := mul_nonneg (sub_nonneg.mpr hab.le) (le_max_left (0:ℝ) (aValue c-lam))
    nlinarith
  have hpoint (t : ℝ) (ht : t∈Ioo (0:ℝ) alpha) :
      alpha*(g t-lam*(k t+l t))+(beta-alpha)*max 0 (aValue c-lam)*k t≤bound := by
    have hcross := rate_cross_zero E₀ E₁ gamma₀ gamma₁ tau hcompat t t ht.1.le ht.1.le
    exact C149.GeneralEarlyWitness.actual_same_witness_pointwise tau C₀ C₁
      (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      p q scale c alpha ((beta-alpha)*max 0 (aValue c-lam)) lam bound
      hTau hNorm hp hq hscale hsum hlo hhi hc hc1 halpha.le
      (mul_nonneg (sub_nonneg.mpr hab.le) (le_max_left _ _)) hbound
      hSupport hUnL hUnR (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
      hcross hC₀ hC₁ hCsum
  have hlate (t : ℝ) (ht : t ∈ Ioo alpha beta) :
      l t=0 ∧ g t=(aValue c)*k t := by
    have hempty := rateCut_eq_empty gamma₁ alpha t hcap₁ ht.1.le
    have hi : IsEmpty ↥(rateCut gamma₁ t) := by rw [hempty]; infer_instance
    let := hi
    constructor
    · dsimp only [l]
      rw [cutFrame_mass,hempty]
      simp
    · have hh := comparisonMass_empty_right C₀ C₁ c hc hc1
        (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      exact hh
  have hnest : ∀ s ∈ Ioo (0:ℝ) alpha, ∀ t ∈ Ioo alpha beta, k t ≤ k s := by
    intro s hs t ht
    exact rate_mass_antitone gamma₀ E₀ C₀ hC₀ (le_of_lt (hs.2.trans ht.1))
  have hkpos : ∀ t, 0≤k t := by
    intro t
    exact rTr_mul_nonneg hC₀ (Matrix.posSemidef_self_mul_conjTranspose _)
  have hsupport := C149.GeneralEarlyIntegral.nested_positive_threshold_integral
    alpha beta (aValue c) lam bound halpha hab g k l hg hk hl hpoint hkpos hlate hnest
  have hY : physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ =
      ∫ t in 0..beta, g t := by
    unfold physicalRateOutput
    apply intervalIntegral.integral_congr
    intro t _
    exact physical_mass_eq C₀ C₁ c hc hc1 _ _
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
  have hX : (∫ t in 0..beta, k t+l t) =
      rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) := by
    rw [intervalIntegral.integral_add (hk 0 beta) (hl 0 beta),rTr_add]
    rw [show (∫ t in 0..beta,k t)=rTr (C₀*rateMatrix E₀ gamma₀) from
      rate_input_integral gamma₀ E₀ C₀ beta hgamma₀ hcap₀]
    rw [show (∫ t in 0..beta,l t)=rTr (C₁*rateMatrix E₁ gamma₁) from
      rate_input_integral gamma₁ E₁ C₁ beta hgamma₁ (fun i => (hcap₁ i).trans hab.le)]
  rw [hY,←hX]
  exact hsupport

end C149.GeneralEarlyPhysical
