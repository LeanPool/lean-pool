/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.VanDerWaalsCriticalInterface.Interval

/-! # Van der Waals critical interface: attainment

Every tolerance is attained by wide or narrow
width, driven critical-volume, critical-temperature,
and pressure targets are attained uniquely inside
their true feasible ranges, and exact finite arrival
at zero critical temperature or pressure, or at the
sharp values away from zero width, is obstructed.
Candidate model only. No added numbers: targets and
tolerances are declared inputs.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section

theorem tolerance_attainment {a b R eps x : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (heps : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ critT a b R sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ critP a b sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ x < critV b sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ sharpT a b R - eps < critT a b R sigma) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hc : sharpT a b R < eps
    · exact ⟨0, by grind, by rw [critT_zero]; exact hc⟩
    · have ht : 0 < eps / 2 := by grind
      have hle : eps / 2 ≤ sharpT a b R := by grind
      refine ⟨recSigmaT a b R (eps / 2),
        (recSigmaT_nonneg_iff ha hb hR ht).mpr hle, ?_⟩
      rw [critT_recSigmaT ha hR ht]; grind
  · obtain ⟨n, hn⟩ := exists_nat_gt (a / (27 * eps))
    refine ⟨(n : Rat) + 1, by have h9 := nat_cast_nonneg n; grind, ?_⟩
    unfold critP
    rw [div_lt_iff_of_pos
      (by have h1 : 0 < (b + (n + 1)) ^ 2 :=
            sq_pos_of_pos (by
              have h2 := nat_cast_nonneg n; grind)
          grind)]
    have hn0 : (0:Rat) ≤ n := nat_cast_nonneg n
    have h1 : a / (27 * eps) < n := hn
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < 27 * eps)] at h1
    have h2 : (b + (n + 1)) ≤ (b + (n + 1)) ^ 2 := by
      have h3 : (1:Rat) ≤ b + (n + 1) := by grind
      have h4 := Rat.mul_le_mul_of_nonneg_left h3
        (by grind : (0:Rat) ≤ b + (n + 1))
      grind
    have h3 : eps * (27 * (b + (n + 1))) ≤ eps * (27 * (b + (n + 1)) ^ 2) := by
      apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
      have h4 := Rat.mul_le_mul_of_nonneg_left h2
        (by grind : (0:Rat) ≤ 27)
      grind
    have h4 : a < eps * (27 * (b + (n + 1))) := by
      have h5 : a < n * (27 * eps) := by grind
      have h6 : n * (27 * eps) ≤ eps * (27 * (b + (n + 1))) := by
        have h7 : (0:Rat) ≤ eps * 27 * b := by
          apply Rat.mul_nonneg _ (by grind)
          apply Rat.mul_nonneg (by grind) (by grind)
        grind
      grind
    grind
  · obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨(n : Rat), nat_cast_nonneg n, ?_⟩
    unfold critV
    have h1 := nat_cast_nonneg n
    grind
  · by_cases hc : sharpT a b R ≤ eps
    · exact ⟨0, by grind, by rw [critT_zero]; grind⟩
    · have ht : 0 < sharpT a b R - eps / 2 := by
        have h1 := sharpT_pos ha hb hR; grind
      have hle : sharpT a b R - eps / 2 ≤ sharpT a b R := by
        grind
      refine ⟨recSigmaT a b R (sharpT a b R - eps / 2),
        (recSigmaT_nonneg_iff ha hb hR ht).mpr hle, ?_⟩
      rw [critT_recSigmaT ha hR ht]; grind

theorem finite_arrival_obstruction {a b R : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) :
    (∀ sigma : Rat, 0 ≤ sigma → 0 < critT a b R sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma → 0 < critP a b sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          (critT a b R sigma = sharpT a b R ↔ sigma = 0))
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          (critP a b sigma = sharpP a b ↔ sigma = 0))
      ∧ (∀ sigma : Rat, (critV b sigma = sharpV b ↔ sigma = 0))
      ∧ (∀ sigma : Rat, 0 < sigma →
          critT a b R sigma < sharpT a b R
            ∧ critP a b sigma < sharpP a b
            ∧ sharpV b < critV b sigma) := by
  refine ⟨fun sigma hs => critT_pos ha hb hR hs,
    fun sigma hs => critP_pos ha hb hs, ?_, ?_, ?_,
    fun sigma hs => ⟨critT_lt_sharpT ha hb hR hs,
      critP_lt_sharpP ha hb hs, sharpV_lt_critV hs⟩⟩
  · intro sigma hs
    constructor
    · intro h
      by_cases hc : sigma = 0
      · exact hc
      · exfalso
        have hlt := critT_lt_sharpT ha hb hR
          (show 0 < sigma by grind)
        grind
    · intro h; subst h; exact critT_zero
  · intro sigma hs
    constructor
    · intro h
      by_cases hc : sigma = 0
      · exact hc
      · exfalso
        have hlt := critP_lt_sharpP ha hb
          (show 0 < sigma by grind)
        grind
    · intro h; subst h; exact critP_zero
  · intro sigma
    simp only [critV, sharpV]
    constructor <;> intro h <;> grind

/-- Attainment for critical-volume, critical-temperature, and ordinary-pressure targets.
The pressure inverse holds temperature and volume fixed. -/
theorem driven_attainment {a b R T V v t p : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hT : 0 < T) (hV : b < V)
    (hv : 3 * b ≤ v) (ht : 0 < t) (htle : t ≤ sharpT a b R)
    (hp : pressure a b R T V 0 ≤ p) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ critV b sigma = v
        ∧ ∀ s2 : Rat, 0 ≤ s2 → critV b s2 = v → s2 = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ critT a b R sigma = t
          ∧ ∀ s2 : Rat, 0 ≤ s2 → critT a b R s2 = t
            → s2 = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ b + sigma < V
          ∧ pressure a b R T V sigma = p
          ∧ ∀ s2 : Rat, b + s2 < V →
              pressure a b R T V s2 = p → s2 = sigma) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨recSigmaV b v, by unfold recSigmaV; grind,
      critV_recSigmaV, ?_⟩
    intro s2 _ h2
    have h3 : critV b s2 = critV b (recSigmaV b v) := by
      rw [h2, critV_recSigmaV]
    exact critV_injective h3
  · refine ⟨recSigmaT a b R t,
      (recSigmaT_nonneg_iff ha hb hR ht).mpr htle,
      critT_recSigmaT ha hR ht, ?_⟩
    intro s2 hs2 h2
    have h3 : critT a b R s2
        = critT a b R (recSigmaT a b R t) := by
      rw [h2, critT_recSigmaT ha hR ht]
    exact critT_injective ha hb hR hs2
      ((recSigmaT_nonneg_iff ha hb hR ht).mpr htle) h3
  · have hV0 : (0:Rat) < V := by grind
    have hq : 0 < p + a / V ^ 2 := by
      have h1 : pressure a b R T V 0
          = R * T / (V - b) - a / V ^ 2 := by
        unfold pressure; grind
      have h2 : 0 < R * T / (V - b) :=
        div_pos_of_pos (Rat.mul_pos hR hT) (by grind)
      grind
    refine ⟨V - b - R * T / (p + a / V ^ 2), ?_, ?_, ?_, ?_⟩
    · have h1 : R * T / (p + a / V ^ 2) ≤ V - b := by
        rw [div_le_iff_of_pos hq]
        have h2 : pressure a b R T V 0
            = R * T / (V - b) - a / V ^ 2 := by
          unfold pressure; grind
        have h3 : R * T / (V - b) ≤ p + a / V ^ 2 := by grind
        rw [div_le_iff_of_pos (by grind : (0:Rat) < V - b)] at h3
        grind
      grind
    · have h1 : 0 < R * T / (p + a / V ^ 2) :=
        div_pos_of_pos (Rat.mul_pos hR hT) hq
      grind
    · have h1 : V - (b + (V - b - R * T / (p + a / V ^ 2)))
          = R * T / (p + a / V ^ 2) := by grind
      unfold pressure
      rw [h1]
      have h2 : R * T ≠ 0 := ne_zero_of_pos (Rat.mul_pos hR hT)
      have h3 : p + a / V ^ 2 ≠ 0 := ne_zero_of_pos hq
      grind
    · intro s2 hs2 h2
      have hsig : b + (V - b - R * T / (p + a / V ^ 2)) < V := by
        have h1 : 0 < R * T / (p + a / V ^ 2) :=
          div_pos_of_pos (Rat.mul_pos hR hT) hq
        grind
      have h3 : pressure a b R T V s2
          = pressure a b R T V
              (V - b - R * T / (p + a / V ^ 2)) := by
        rw [h2]
        have h1 : V - (b + (V - b - R * T / (p + a / V ^ 2)))
            = R * T / (p + a / V ^ 2) := by grind
        unfold pressure
        rw [h1]
        have h4 : R * T ≠ 0 := ne_zero_of_pos (Rat.mul_pos hR hT)
        have h5 : p + a / V ^ 2 ≠ 0 := ne_zero_of_pos hq
        grind
      exact pressure_injective hR hT hs2 hsig h3

/-- A positive critical-pressure target is attainable exactly when its inverse square has a
rational root at least as large as the zero-width excluded volume. -/
theorem critical_pressure_attained_iff {a b target : Rat}
    (ha : 0 < a) (hb : 0 < b) (htarget : 0 < target) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ critP a b sigma = target) ↔
      ∃ excludedVolume : Rat, b ≤ excludedVolume ∧
        excludedVolume ^ 2 = a / (27 * target) := by
  constructor
  · rintro ⟨sigma, nonnegative, reading⟩
    refine ⟨b + sigma, by grind, ?_⟩
    rw [← reading, critP_sq_readout ha hb nonnegative]
  · rintro ⟨excludedVolume, lower, square⟩
    have denominatorPositive : 0 < 27 * target :=
      Rat.mul_pos (by decide) htarget
    have denominatorNonzero := ne_zero_of_pos denominatorPositive
    have scaledSquare : excludedVolume ^ 2 * (27 * target) = a := by
      rw [square]
      exact Rat.div_mul_cancel denominatorNonzero
    refine ⟨excludedVolume - b, by grind, ?_⟩
    have effective : b + (excludedVolume - b) = excludedVolume := by grind
    have volumePositive : 0 < excludedVolume := by grind
    have squarePositive := sq_pos_of_pos volumePositive
    have nonzeroDenominator := ne_zero_of_pos
      (Rat.mul_pos (by decide : (0 : Rat) < 27) squarePositive)
    unfold critP
    rw [effective]
    have scale : target * (27 * excludedVolume ^ 2) = a := by grind
    rw [← scale, Rat.mul_div_cancel nonzeroDenominator]
