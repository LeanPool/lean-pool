/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.BoundJ.Kernel
import LeanPool.FPPFluctuations.Fresh.Low
import LeanPool.FPPFluctuations.Fresh.Lower
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Gate.Net
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.IndependentRefresh
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.BridgeInfo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The fresh test for every candidate rectangle at a record scale

Lemma `fresh` of the pinned manuscript (lines 670–687).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace FPPFluctuations.Fresh

universe u

open Strip Gate Record Shift Exp BoundJ

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem dist_le_gate_coords (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    dist x y ≤ |xi p θ x - xi p θ y| + |eta p θ x - eta p θ y| := by
  let a := xi p θ x - xi p θ y
  let b := eta p θ x - eta p θ y
  apply (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))
    two_ne_zero).mp
  rw [dist_sq_eq_xi_eta p θ]
  change a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2
  nlinarith only [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- Strip clearance and containment in the annulus used to measure the exceptional event. -/
private theorem fresh_gate_containment {p : ℤ × ℤ} {n h θ σ K P ℓ H D : ℝ}
    (hi : IsInterior n h p) (hσ : |σ| = 1) (hK : 0 ≤ K) (hD : 2 ≤ D)
    (hP : 2 * D + 2 ≤ P) (hℓ : 0 < ℓ)
    (hw : (K + 1) * Real.sqrt (ℓ * H) ≤ ℓ)
    (hroom : (P + 2) * ℓ + 2 ≤ h ^ (6000 : ℝ)) :
    gateRect (label p) θ σ K P ℓ H ⊆ {x | 2 ≤ Pt.lon x ∧ Pt.lon x ≤ n - 2} ∧
    gateBox (label p) θ σ K P ℓ H ⊆ strip n ∧
    gateRect (label p) θ σ K P ℓ H ⊆ closedBall (gateLo (label p) θ σ K P ℓ H) (D * ℓ) ∧
    closedBall (gateLo (label p) θ σ K P ℓ H) (D * ℓ) ⊆
      annulus (label p) (P * ℓ / 2) (2 * P * ℓ) := by
  let z := label p
  let w := Real.sqrt (ℓ * H)
  let R := gateRect z θ σ K P ℓ H
  let y := gateLo z θ σ K P ℓ H
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hwℓ : w ≤ ℓ := by nlinarith only [hw, mul_nonneg hK hw₀]
  have hP₀ : 0 ≤ P := by linarith
  have hshift : |σ * K * w| = K * w := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hK, abs_of_nonneg hw₀]
  have hyξ : xi z θ y = P * ℓ := xi_gatePt ..
  have hyη : eta z θ y = σ * K * w := eta_gatePt ..
  have hradius : R ⊆ closedBall z ((P + 2) * ℓ) := by
    intro x hx
    change P * ℓ ≤ xi z θ x ∧ xi z θ x ≤ (P + 1) * ℓ ∧
      |eta z θ x - σ * K * w| ≤ w at hx
    have heta := abs_add_le (eta z θ x - σ * K * w) (σ * K * w)
    rw [sub_add_cancel, hshift] at heta
    have hd := dist_le_gate_coords z θ x z
    rw [xi_self, eta_self, sub_zero, sub_zero,
      abs_of_nonneg ((mul_nonneg hP₀ hℓ.le).trans hx.1)] at hd
    exact mem_closedBall.mpr (by linarith only [hd, heta, hx.2.1, hx.2.2, hw])
  have hzlo := hi.1
  have hzhi := hi.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hd := (gate_abs_lon_sub_le_dist x z).trans (mem_closedBall.mp (hradius hx))
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    exact ⟨by linarith only [hl, hzlo, hroom], by linarith only [hu, hzhi, hroom]⟩
  · intro x hx
    have hball : x ∈ closedBall z (((P + 2) * ℓ) + 2) := by
      have hh := cthickening_subset_of_subset 2 hradius hx
      rwa [cthickening_closedBall (by positivity) (by positivity), add_comm] at hh
    obtain ⟨hl, hu⟩ := abs_le.mp
      ((gate_abs_lon_sub_le_dist x z).trans (mem_closedBall.mp hball))
    exact ⟨by linarith only [hl, hzlo, hroom], by linarith only [hu, hzhi, hroom]⟩
  · intro x hx
    change P * ℓ ≤ xi z θ x ∧ xi z θ x ≤ (P + 1) * ℓ ∧
      |eta z θ x - σ * K * w| ≤ w at hx
    have hd := dist_le_gate_coords z θ x y
    rw [hyξ, hyη, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
    have hDℓ : 2 * ℓ ≤ D * ℓ := mul_le_mul_of_nonneg_right hD hℓ.le
    exact mem_closedBall.mpr (by linarith only [hd, hx.2.1, hx.2.2, hwℓ, hDℓ])
  · intro x hx
    have hxy : dist x y ≤ D * ℓ := mem_closedBall.mp hx
    have hlo := gate_abs_xi_le_dist z θ y
    rw [hyξ, abs_of_nonneg (mul_nonneg hP₀ hℓ.le)] at hlo
    have hhi := dist_le_gate_coords z θ y z
    rw [hyξ, hyη, xi_self, eta_self, sub_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hP₀ hℓ.le), hshift] at hhi
    change P * ℓ / 2 ≤ dist x z ∧ dist x z ≤ 2 * P * ℓ
    have hPℓ := mul_le_mul_of_nonneg_right hP hℓ.le
    rw [add_mul, mul_assoc] at hPℓ
    have hKw : K * w ≤ ℓ := by nlinarith only [hw, hw₀]
    have hDℓ : 0 ≤ D * ℓ := mul_nonneg (by linarith only [hD]) hℓ.le
    exact ⟨by linarith only [hlo, dist_triangle_left y z x, hxy, hPℓ, hDℓ, hℓ],
      by linarith only [dist_triangle x y z, hhi, hxy, hPℓ, hKw, hDℓ, hℓ]⟩

/-- The ceiling scale grows without bound, while the gate fits inside the interior margin. -/
private theorem fresh_scales_eventually (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    {m M A K P : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hA : 0 < A) (hK : 0 ≤ K) (hP : 0 ≤ P) (kmin smin : ℝ) :
    ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ max 1 kmin ≤ (unitsK A h : ℝ) ∧
      ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
        smin ≤ s ∧ 1 ≤ (unitsK A h : ℝ) * s ∧
        (unitsK A h : ℝ) * s ≤ h ^ (4001 : ℝ) ∧
        (K + 1) * Real.sqrt ((unitsK A h * s) * (unitsK A h * envelope X s)) ≤ unitsK A h * s ∧
        (P + 2) * (unitsK A h * s) + 2 ≤ h ^ (6000 : ℝ) := by
  let ε : ℝ := ((K + 1) ^ 2)⁻¹
  have hK₁ : 0 < K + 1 := by linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
    ((tendsto_envelope_div X hnorm hm hX).eventually_lt_const hε)
  have hklarge : ∀ᶠ h : ℝ in atTop, max 1 kmin ≤ A * Real.log h :=
    (Real.tendsto_log_atTop.const_mul_atTop hA).eventually_ge_atTop _
  have hkupper : ∀ᶠ h : ℝ in atTop, ‖Real.log h‖ ≤ (1 / (2 * A)) * ‖id h‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop smin, eventually_ge_atTop s₀,
    eventually_ge_atTop (P + 4), hklarge, hkupper] with h hh hmin hh₀ hhP hklo hkhi
  have hh₁ : 1 ≤ h := by linarith
  have hhpos : 0 < h := by linarith
  let k := unitsK A h
  have hk₁ : max 1 kmin ≤ (k : ℝ) := hklo.trans (Nat.le_ceil _)
  have hkpos : 0 < (k : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hk₁)
  have hlog : A * Real.log h ≤ h / 2 := by
    change |Real.log h| ≤ (1 / (2 * A)) * |h| at hkhi
    rw [abs_of_nonneg (Real.log_nonneg hh₁), abs_of_pos hhpos] at hkhi
    have hh' := mul_le_mul_of_nonneg_left hkhi hA.le
    have heq : A * ((1 / (2 * A)) * h) = h / 2 := by field_simp
    rwa [heq] at hh'
  have hkh : (k : ℝ) ≤ h := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hA.le (Real.log_nonneg hh₁))
    change (k : ℝ) < A * Real.log h + 1 at hceil
    linarith only [hceil, hlog, hh]
  refine ⟨hh₁, hk₁, ?_⟩
  intro s hslo hshi
  have hhpow : h ≤ h ^ (100 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh₁ (show (1 : ℝ) ≤ 100 by norm_num)
  have hhs := hhpow.trans hslo
  have hs₁ := hh₁.trans hhs
  have hspos := hhpos.trans_le hhs
  let ℓ : ℝ := k * s
  let H : ℝ := k * envelope X s
  have hℓ₁ : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le ((le_max_left _ _).trans hk₁) hs₁
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hℓhi : ℓ ≤ h ^ (4001 : ℝ) := calc
    ℓ ≤ h * h ^ (4000 : ℝ) := mul_le_mul hkh hshi hspos.le hhpos.le
    _ = h ^ (4001 : ℝ) := by
      nth_rw 1 [← Real.rpow_one h]
      rw [← Real.rpow_add hhpos]
      norm_num
  have hR : envelope X s ≤ ε * s :=
    (div_lt_iff₀ hspos).mp (hs₀ s (hh₀.trans hhs)) |>.le
  have hR₀ : 0 ≤ envelope X s := (Real.rpow_nonneg hspos.le _).trans (trialScale_envelope X hs₁).2.1
  have hH₀ : 0 ≤ H := mul_nonneg hkpos.le hR₀
  have hw : (K + 1) * Real.sqrt (ℓ * H) ≤ ℓ := by
    have hH : H ≤ ε * ℓ := calc
      H ≤ (k : ℝ) * (ε * s) := mul_le_mul_of_nonneg_left hR hkpos.le
      _ = ε * ℓ := by dsimp [ℓ]; ring
    have heq : (K + 1) ^ 2 * ε = 1 := mul_inv_cancel₀ (pow_ne_zero _ hK₁.ne')
    apply (pow_le_pow_iff_left₀ (mul_nonneg hK₁.le (Real.sqrt_nonneg _)) hℓpos.le
      two_ne_zero).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓpos.le hH₀)]
    calc
      _ ≤ (K + 1) ^ 2 * (ℓ * (ε * ℓ)) := by gcongr
      _ = ℓ ^ 2 := by
        calc
          _ = ((K + 1) ^ 2 * ε) * ℓ ^ 2 := by ring
          _ = _ := by rw [heq, one_mul]
  have hroom : (P + 2) * ℓ + 2 ≤ h ^ (6000 : ℝ) := calc
    _ ≤ (P + 4) * ℓ := by linarith only [hℓ₁]
    _ ≤ h * h ^ (4001 : ℝ) := mul_le_mul hhP hℓhi hℓpos.le hhpos.le
    _ = h ^ (4002 : ℝ) := by
      nth_rw 1 [← Real.rpow_one h]
      rw [← Real.rpow_add hhpos]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num)
  exact ⟨hmin.trans hhs, hℓ₁, hℓhi, hw, hroom⟩

/-- The choice of `A` absorbs the polynomial from the lower-test tail and candidate count. -/
private theorem fresh_candidate_bound {C ℓ p c B A h : ℝ} {k : ℕ}
    (hC : 0 < C) (hℓ : 1 ≤ ℓ) (hp : 0 < p) (hA : 2 * 4001 * (C + 2) ≤ A)
    (hh : 1 ≤ h) (hℓhi : ℓ ≤ h ^ (4001 : ℝ)) (hlog : A * Real.log h ≤ k)
    (hk : 2 * Real.log (2 * (4 * Real.pi + 4) * C) ≤ k)
    (hB : 2 - Real.log p ≤ c * B) :
    ((gateCands ℓ).card : ℝ) * (C * ℓ ^ C * Real.exp (-(c * B * k)) / (p ^ k / 2)) ≤
      Real.exp (-(k : ℝ)) := by
  let D := 2 * (4 * Real.pi + 4) * C
  have hD : 0 < D := by dsimp [D]; positivity
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hhpos : 0 < h := zero_lt_one.trans_le hh
  have hlogℓ := Real.log_le_log hℓpos hℓhi
  rw [Real.log_rpow hhpos] at hlogℓ
  have hpower : (C + 2) * Real.log ℓ ≤ (k : ℝ) / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlogℓ (show 0 ≤ C + 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hA (Real.log_nonneg hh)
    linarith only [h₁, h₂, hlog]
  have hcard : ((gateCands ℓ).card : ℝ) ≤ (4 * Real.pi + 4) * ℓ ^ 2 := by
    have hsq : 1 ≤ ℓ ^ 2 := by nlinarith only [hℓ, sq_nonneg (ℓ - 1)]
    linarith only [card_gateCands_le ℓ, hsq]
  have hrate := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) k)
  have heq : p ^ k = Real.exp (Real.log p * k) := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hp]
  calc
    _ ≤ ((4 * Real.pi + 4) * ℓ ^ 2) *
        (C * ℓ ^ C * Real.exp (-(c * B * k)) / (p ^ k / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = D * ℓ ^ (C + 2) * Real.exp (-(c * B * k)) / p ^ k := by
      rw [Real.rpow_add hℓpos, Real.rpow_two]
      dsimp [D]
      field_simp
    _ = Real.exp (Real.log D + (C + 2) * Real.log ℓ - c * B * k - Real.log p * k) := by
      conv_lhs => rw [Real.rpow_def_of_pos hℓpos, heq, ← Real.exp_log hD]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_add, mul_comm (C + 2) (Real.log ℓ),
        Real.exp_neg, div_eq_mul_inv (Real.exp _ * Real.exp _) (Real.exp (c * B * k))]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk, hpower, hrate])

/-- Removing a set of mass at most half the lower bound preserves at least half the mass. -/
private theorem fresh_le_measure_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S T G : Set Ω} {r : ℝ} (hr : 0 < r)
    (hS : ENNReal.ofReal r ≤ μ S) (hT : μ T ≤ ENNReal.ofReal (r / 2))
    (hG : ∀ᵐ ω ∂μ, ω ∈ S \ T → ω ∈ G) :
    r / 2 ≤ (μ G).toReal := by
  have hSm := ENNReal.toReal_mono (measure_ne_top μ S) hS
  have hTm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  rw [ENNReal.toReal_ofReal hr.le] at hSm
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2)] at hTm
  have hsum : μ S ≤ μ T + μ G :=
    (measure_le_inter_add_sdiff μ S T).trans
      (add_le_add (measure_mono inter_subset_right) (measure_mono_ae hG))
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hreal
  linarith only [hSm, hTm, hreal]

/-- Markov bounds the upper level set of the localized conditional failure probability. -/
private theorem fresh_candidate_event (X : Setting.{u} 1) {R Q U : Set (Pt 1)}
    {S T G : Set X.Ω} {r b : ℝ} (hr : 0 < r)
    (hQU : Q ⊆ U) (hT : X.P T ≤ ENNReal.ofReal b)
    (hMass : ∀ᵐ ω ∂X.P, Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P ω S = X.P S)
    (hS : ENNReal.ofReal r ≤ X.P S)
    (hAvg : (∫⁻ ω, Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P ω T ∂X.P) ≤ X.P T)
    (hLocal : ∃ f : X.Ω → ℝ≥0∞, Measurable[X.info Q] f ∧
      ∀ᵐ ω ∂X.P, Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P ω T = f ω)
    (hGood : ∀ᵐ ω ∂X.P, ∀ᵐ ω' ∂Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P ω,
      ω' ∈ S \ T → ω' ∈ G) :
    ∃ E : Set X.Ω, MeasurableSet[X.info U] E ∧
      X.P E ≤ ENNReal.ofReal (b / (r / 2)) ∧
      ∀ᵐ ω ∂X.P, ω ∉ E →
        r / 2 ≤ (Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P ω G).toReal := by
  obtain ⟨f, hf, heq⟩ := hLocal
  let κ := Infra.Resampling.sigmaKernel (X.info Rᶜ) X.P
  have : ProbabilityTheory.IsMarkovKernel κ := by
    unfold κ Infra.Resampling.sigmaKernel
    infer_instance
  change (fun ω => κ ω T) =ᵐ[X.P] f at heq
  let q := ENNReal.ofReal (r / 2)
  have hq : 0 < r / 2 := by positivity
  let E : Set X.Ω := {ω | q ≤ f ω}
  have hfambient : Measurable f := hf.mono (X.info_le Q) le_rfl
  have hint : (∫⁻ ω, f ω ∂X.P) ≤ X.P T :=
    (lintegral_congr_ae heq.symm).trans_le hAvg
  refine ⟨E, measurableSet_le measurable_const (hf.mono (X.info_mono hQU) le_rfl), ?_, ?_⟩
  · rw [ENNReal.ofReal_div_of_pos hq]
    exact (meas_ge_le_lintegral_div hfambient.aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hint.trans hT) _)
  · filter_upwards [hMass, heq, hGood] with ω hωS hωT hωG hωE
    have hsmall : κ ω T ≤ q := by
      change ¬q ≤ f ω at hωE
      exact hωT.trans_le (lt_of_not_ge hωE).le
    exact fresh_le_measure_of_ae (κ ω) hr (hωS.symm ▸ hS) hsmall hωG

/-- **Lemma `fresh`** (lines 670–687). The exceptional event for all candidate rectangles is
measurable from the noise in the annulus with radii `Pℓ/2` and `2Pℓ` about the label. Outside
that event, every candidate passes the fresh test almost surely. -/
theorem fresh_of_neg_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f c₀ : ℝ, 0 < c₀ ∧
    ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ s : ℝ, IsRecord X s → h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒴 : Set X.Ω,
        MeasurableSet[X.info (annulus (label p) (P * (unitsK A h * s) / 2)
          (2 * P * (unitsK A h * s)))] 𝒴 ∧
        X.P 𝒴 ≤ ENNReal.ofReal (Real.exp (-(c₀ * unitsK A h))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒴 → ∀ θσ ∈ gateCands (unitsK A h * s),
          FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
            (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω := by
  classical
  obtain ⟨c₁, p₁, hc₁, hp₁, hp₁le, k₀, s₀, hlow⟩ :=
    exists_goodLow_event_of_neg m M X hnorm hm hX hneg
  obtain ⟨C, C_Q, c, hC, _hCQ, hc, hlower⟩ :=
    exists_goodLower_event_of_growth m M X hnorm hm hX hgrowth
  let B₂ := max 1 ((2 - Real.log p₁) / c)
  -- The ball must contain both the determining region and the resampled rectangle.
  let D := max 2 C_Q
  have hB₂ : 1 ≤ B₂ := le_max_left _ _
  have hB : 2 - Real.log p₁ ≤ c * B₂ := by
    have hd := (div_le_iff₀ hc).mp (le_max_right 1 ((2 - Real.log p₁) / c))
    simpa only [mul_comm] using hd
  obtain ⟨s₁, hlower⟩ := hlower B₂ hB₂
  refine ⟨c₁, p₁, hc₁, hp₁, hp₁le, B₂, hB₂, 2 * D + 2, 1, zero_lt_one, ?_⟩
  intro g _hg hg₁ K hK P hP
  refine ⟨2 * 4001 * (C + 2), ?_⟩
  intro A hA
  have hApos : 0 < A := (show 0 < 2 * 4001 * (C + 2) by positivity).trans_le hA
  have hD : 2 ≤ D := le_max_left _ _
  have hP₀ : 0 ≤ P := by linarith only [hD, hP]
  let kmin := max k₀ (2 * Real.log (2 * (4 * Real.pi + 4) * C))
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.mp
    (fresh_scales_eventually X hnorm hm hX hApos hK hP₀ kmin (max s₀ s₁))
  refine ⟨h₀, ?_⟩
  intro h hh s hsrec hslo hshi n a b hn hab p hi
  obtain ⟨hh₁, hkmin, hscales⟩ := hh₀ h hh
  obtain ⟨hsmin, hℓ₁, hℓhi, hw, hroom⟩ := hscales s hslo hshi
  let k := unitsK A h
  let ℓ : ℝ := k * s
  let H : ℝ := k * envelope X s
  let U := annulus (label p) (P * ℓ / 2) (2 * P * ℓ)
  let F := gateCands ℓ
  let I := {i // i ∈ F}
  let t (i : I) := FreshTest X hm hX n a b hn hab p i.val.1 i.val.2 K P ℓ H g B₂ p₁ k
  let r : ℝ := p₁ ^ k
  let b₀ : ℝ := C * ℓ ^ C * Real.exp (-(c * B₂ * k))
  have hr : 0 < r := pow_pos hp₁ _
  have hkmin' : kmin ≤ (k : ℝ) := (le_max_right _ _).trans hkmin
  have hk₁ : 1 ≤ k := Nat.one_le_cast.mp ((le_max_left _ _).trans hkmin)
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hall (i : I) : ∃ E : Set X.Ω, MeasurableSet[X.info U] E ∧
      X.P E ≤ ENNReal.ofReal (b₀ / (r / 2)) ∧
      ∀ᵐ ω ∂X.P, ω ∉ E → t i ω := by
    let θ := i.val.1
    let σ := i.val.2
    have hσmem : σ ∈ ({-1, 1} : Finset ℝ) := (Finset.mem_product.mp i.property).2
    have hσ : |σ| = 1 := by
      rcases (show σ = -1 ∨ σ = 1 by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hσmem) with he | he
      · rw [he, abs_neg, abs_one]
      · rw [he, abs_one]
    let R := gateRect (label p) θ σ K P ℓ H
    let z := gateLo (label p) θ σ K P ℓ H
    let Q := closedBall z (D * ℓ)
    obtain ⟨hdeep, hstrip, hRQ, hQU⟩ :=
      fresh_gate_containment (θ := θ) hi hσ hK hD hP hℓpos hw hroom
    obtain ⟨S, hSm, hSp, hSl⟩ := hlow s ((le_max_left _ _).trans hsmin) hsrec k
      ((le_max_left _ _).trans hkmin') p θ σ K P
    obtain ⟨T, hTm, hTp, hTl⟩ := hlower s ((le_max_right _ _).trans hsmin) k hk₁ p θ σ K P
    have hTQ : MeasurableSet[X.info Q] T :=
      X.info_mono (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) C_Q) hℓpos.le)) T hTm
    have hRm : MeasurableSet R := measurableSet_gateRect (label p) θ σ K P ℓ H
    have hRfr : volume (frontier R) = 0 := volume_frontier_gateRect (label p) θ σ K P ℓ H
    have hQfr : volume (frontier Q) = 0 :=
      measure_mono_null (frontier_closedBall_subset_sphere) (Measure.addHaar_sphere volume z _)
    have hInd := Proofs.Gain.Bridge.indep_info_compl X.toNoiseModel hRm hRfr
    have hMass := Proofs.Classical.sigmaKernel_apply_eq_of_indep X.P
      (X.info_le Rᶜ) (X.info_le R) hInd hSm
    let G : Set X.Ω := {ω | GoodLow X hm hX n a b hn hab p θ σ K P ℓ H g ω ∧
      GoodLower X hm hX n a b hn hab p θ σ K P ℓ H B₂ ω}
    have hgood : ∀ᵐ ω ∂X.P, ω ∈ S \ T → ω ∈ G := by
      filter_upwards [hSl, hTl] with ω hS hT hω
      exact ⟨hS hω.1 n a b hn hab hdeep g hg₁, hT hω.2 n a b hn hab hstrip⟩
    exact fresh_candidate_event X hr hQU hTp hMass hSp (lintegral_sigmaKernel_le X R T)
      (exists_info_version_sigmaKernel X hRm isClosed_closedBall.measurableSet hRQ hRfr hQfr hTQ)
      (ae_ae_sigmaKernel_of_ae X R hgood)
  choose E hEm hEp hEt using hall
  -- The bad event is the union of the upper level sets of the localized kernel masses.
  let Y := ⋃ i, E i
  refine ⟨Y, MeasurableSet.iUnion hEm, ?_, ?_⟩
  · have hbound := fresh_candidate_bound hC hℓ₁ hp₁ hA hh₁ hℓhi (Nat.le_ceil _)
      ((le_max_right _ _).trans hkmin') hB
    calc
      X.P Y ≤ ∑' i, X.P (E i) := measure_iUnion_le E
      _ ≤ ∑' _ : I, ENNReal.ofReal (b₀ / (r / 2)) := tsum_le_tsum hEp
      _ = ENNReal.ofReal (((gateCands ℓ).card : ℝ) * (b₀ / (r / 2))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp (-(1 * (k : ℝ)))) := by
        rw [one_mul]
        exact ENNReal.ofReal_le_ofReal hbound
  · filter_upwards [ae_all_iff.mpr hEt] with ω hω hY i hi
    exact hω ⟨i, hi⟩ (fun he => hY (mem_iUnion_of_mem ⟨i, hi⟩ he))

end FPPFluctuations.Fresh
