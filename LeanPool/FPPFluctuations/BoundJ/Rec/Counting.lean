/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.BoundJ.Kernel
import LeanPool.FPPFluctuations.BoundJ.Measurable
import LeanPool.FPPFluctuations.BoundJ.Window
import LeanPool.FPPFluctuations.BoundJ.Rec.Scales
import LeanPool.FPPFluctuations.Gate.Net
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Card.Arithmetic

/-! Counting the union of the end windows from finitely many candidate scales. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace FPPFluctuations.BoundJ

universe u

open Strip Gate Record Shift

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem rec_gate_count (I : Finset ℝ) (ℓ : ℝ → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (hpi : 4 * Real.pi + 4 ≤ T) (hI : (I.card : ℝ) ≤ T)
    (hℓ : ∀ s ∈ I, 0 ≤ ℓ s ∧ ℓ s ≤ T) :
    ((I.sigma fun s => gateCands (ℓ s)).card : ℝ) ≤ T ^ 4 := by
  classical
  rw [Finset.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ s ∈ I, T ^ 3 := Finset.sum_le_sum fun s hs => by
      obtain ⟨hl, hlu⟩ := hℓ s hs
      have hsq := pow_le_pow_left₀ hl hlu 2
      have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
      calc
        _ ≤ 4 * Real.pi * ℓ s ^ 2 + 4 := card_gateCands_le _
        _ ≤ (4 * Real.pi + 4) * T ^ 2 := by
          nlinarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * Real.pi), hT2]
        _ ≤ T ^ 3 := by
          convert mul_le_mul_of_nonneg_right hpi (sq_nonneg T) using 1
          ring
    _ = (I.card : ℝ) * T ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T ^ 4 := by
      convert mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ T ^ 3) using 1
      ring

/-- A common counting bound for the union of the end windows of all candidate scales.
The probability estimate costs one factor for the number of rectangles. The window count
costs another factor for the number of scales. -/
theorem rec_lintegral_good_le (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (I : Finset ℝ) (ℓ H endRadius endLength : ℝ → ℝ) (K P h T C : ℝ)
    (hT : 1 ≤ T) (hC : 0 < C) (hI : (I.card : ℝ) ≤ T)
    (hpi : 4 * Real.pi + 4 ≤ T) (hCT : 9 * C ≤ T) (hMT : 2 * (1 + 2 * M) ≤ T)
    (hℓ : ∀ s ∈ I, 0 ≤ ℓ s ∧ ℓ s ≤ T)
    (hrad : ∀ s ∈ I, 1 ≤ endRadius s ∧ endRadius s ≤ T)
    (hlen : ∀ s ∈ I, 0 ≤ endLength s ∧ endLength s ≤ T)
    (hwindow : ∀ (Fr : Frame m M) (h c L : ℝ), 1 ≤ h → 0 ≤ L →
      {p | IsEndWindow Fr h c L p}.Finite ∧
        (({p | IsEndWindow Fr h c L p}).ncard : ℝ) ≤ C * (1 + h + L) ^ 2)
    (S : ℤ × ℤ → Set X.Ω) (hS : ∀ p, NullMeasurableSet (S p) X.P)
    {q : ℝ≥0∞} (hq : q ≠ 0)
    (htest : ∀ c p, ∀ᵐ ω ∂X.P, ω ∈
        {ω | (frameOf X hm hX n a b hn hab ω).IsContact h c p} ∩ S p →
      ∃ s ∈ I, ∃ θσ ∈ gateCands (ℓ s), q ≤
        Infra.Resampling.sigmaKernel (X.info (gateRect (label p) θσ.1 θσ.2 K P (ℓ s) (H s))ᶜ)
          X.P ω {ω' | IsEndWindow (frameOf X hm hX n a b hn hab ω')
            (endRadius s) c (endLength s) p}) :
    contactMassOn X hm hX n a b hn hab h S ≤ q⁻¹ * ENNReal.ofReal (T ^ 10) := by
  classical
  let W (s c : ℝ) (p : ℤ × ℤ) := {ω | IsEndWindow (frameOf X hm hX n a b hn hab ω)
    (endRadius s) c (endLength s) p}
  let E (c : ℝ) (p : ℤ × ℤ) := ⋃ s ∈ I, W s c p
  let F := I.sigma fun s => gateCands (ℓ s)
  have hcard : (F.card : ℝ) ≤ T ^ 4 := rec_gate_count I ℓ hT hpi hI hℓ
  have hEm (c : ℝ) (p : ℤ × ℤ) : NullMeasurableSet (E c p) X.P :=
    I.nullMeasurableSet_biUnion fun s _ =>
      nullMeasurableSet_isEndWindow m M X hm hX n a b hn hab (endRadius s) c (endLength s) p
  have hEc (c : ℝ) (p : ℤ × ℤ) (ω : X.Ω) (hw : ω ∈ E c p) :
      (frameOf X hm hX n a b hn hab ω).IsContact T c p := by
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp hw
    exact rec_isContact_mono (hrad s hs).2 hp.1
  have hcount (c : ℝ) (ω : X.Ω) :
      {p | ω ∈ E c p}.Finite ∧ (({p | ω ∈ E c p}).ncard : ℝ) ≤ T ^ 4 := by
    let B (s : ℝ) := {p | IsEndWindow (frameOf X hm hX n a b hn hab ω)
      (endRadius s) c (endLength s) p}
    have heq : {p | ω ∈ E c p} = ⋃ s ∈ I, B s := by
      ext p
      simp only [mem_ofPred_eq, E, B, W, mem_iUnion]
    have hB (s : ℝ) (hs : s ∈ I) := hwindow (frameOf X hm hX n a b hn hab ω)
      (endRadius s) c (endLength s) (hrad s hs).1 (hlen s hs).1
    rw [heq]
    refine ⟨I.finite_toSet.biUnion fun s hs => (hB s hs).1, ?_⟩
    calc
      _ ≤ ∑ s ∈ I, ((B s).ncard : ℝ) := by
        exact_mod_cast I.set_ncard_biUnion_le B
      _ ≤ ∑ s ∈ I, T ^ 3 := Finset.sum_le_sum fun s hs => by
        have hsq : (1 + endRadius s + endLength s) ^ 2 ≤ (3 * T) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [(hrad s hs).1, (hlen s hs).1])
            (by linarith only [hT, (hrad s hs).2, (hlen s hs).2]) 2
        calc
          _ ≤ C * (1 + endRadius s + endLength s) ^ 2 := (hB s hs).2
          _ ≤ C * (3 * T) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
          _ = (9 * C) * T ^ 2 := by ring
          _ ≤ T ^ 3 := by
            convert mul_le_mul_of_nonneg_right hCT (sq_nonneg T) using 1
            ring
      _ = (I.card : ℝ) * T ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ 4 := by
        convert mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ T ^ 3) using 1
        ring
  have hmass := lintegral_tsum_measure_le_of_count m M X hm hX n a b hn hab
    (zero_le_one.trans hT) (by positivity : 0 ≤ T ^ 4) E hEm hEc hcount
  have hqt : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq
  let D := q⁻¹ * ENNReal.ofReal (T ^ 4)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hqt ENNReal.ofReal_ne_top
  rw [contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab h S hS]
  calc
    _ ≤ ∫⁻ c, D * ∑' p, X.P (E c p) := by
      apply lintegral_mono
      intro c
      simp only
      rw [← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro p
      calc
        _ ≤ q⁻¹ * ∑ i ∈ F, X.P (W i.1 c p) :=
          measure_le_sum_of_sigmaKernel X F
            (fun i => gateRect (label p) i.2.1 i.2.2 K P (ℓ i.1) (H i.1))
            (fun i => W i.1 c p) _ hq (by
              filter_upwards [htest c p] with ω hw he
              obtain ⟨s, hs, θσ, hθσ, hκ⟩ := hw he
              exact ⟨⟨s, θσ⟩, Finset.mem_sigma.mpr ⟨hs, hθσ⟩, hκ⟩)
        _ ≤ D * X.P (E c p) := by
          dsimp only [D]
          rw [mul_assoc]
          gcongr
          calc
            _ ≤ ∑ _i ∈ F, X.P (E c p) := Finset.sum_le_sum fun i hi =>
              measure_mono (fun _ hw => mem_iUnion₂.mpr ⟨i.1, (Finset.mem_sigma.mp hi).1, hw⟩)
            _ = (F.card : ℝ≥0∞) * X.P (E c p) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ENNReal.ofReal (T ^ 4) * X.P (E c p) := by
              have hc' : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (T ^ 4) := by
                simpa using ENNReal.ofReal_le_ofReal hcard
              gcongr
    _ = D * ∫⁻ c, ∑' p, X.P (E c p) := lintegral_const_mul' _ _ hD
    _ ≤ q⁻¹ * ENNReal.ofReal (T ^ 10) := by
      have hb : T ^ 4 * (2 * (1 + 2 * M) * T) ≤ T ^ 6 := by
        calc
          _ ≤ T ^ 4 * (T * T) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMT (by positivity)) (by
            positivity)
          _ = T ^ 6 := by ring
      calc
        _ ≤ D * ENNReal.ofReal (T ^ 6) := by
          exact mul_le_mul' le_rfl (hmass.trans (ENNReal.ofReal_le_ofReal hb))
        _ = _ := by
          dsimp only [D]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add]

end FPPFluctuations.BoundJ
