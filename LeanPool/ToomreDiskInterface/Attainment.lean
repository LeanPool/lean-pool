/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Evolution

/-! # Toomre disk interface: attainment

Tolerance attainment by width, exact marginal
attainment only at the critical width squared,
finite-arrival obstructions, and driven
attainment of declared peak, minimum, and
squared Toomre targets with admissibility
exactly dispersion at least the sharp value.
Candidate model only; declared inputs only.
-/

namespace LeanPool.ToomreDiskInterface

public section

theorem exists_widthSq_stable {K B v : Rat}
    (hK : 0 < K) (hB : 0 < B) (hv : 0 < v) :
    ∃ w : Rat, 0 ≤ w
      ∧ 1 ≤ qSq K B (v * v + w)
      ∧ ∀ k : Rat, 0 ≤ k →
          0 ≤ omegaSq K B (v * v + w) k := by
  by_cases hc : critDispSq K B ≤ v * v
  · refine ⟨0, by grind, ?_, ?_⟩
    · have hD : 0 < v * v + 0 := by
        have := sq_pos_of_ne (show v ≠ 0 by grind)
        grind
      exact (qSq_ge_one_iff hK hB hD).mpr
        (show critDispSq K B ≤ v * v + 0 by grind)
    · have hD : 0 < v * v + 0 := by
        have := sq_pos_of_ne (show v ≠ 0 by grind)
        grind
      have hq : 1 ≤ qSq K B (v * v + 0) :=
        (qSq_ge_one_iff hK hB hD).mpr
          (show critDispSq K B ≤ v * v + 0 by grind)
      exact (stable_all_iff hK hB hD).mpr hq
  · refine ⟨critDispSq K B - v * v, by grind, ?_, ?_⟩
    · have hD : 0 < v * v
          + (critDispSq K B - v * v) := by
        have := critDispSq_pos hK hB
        grind
      exact (qSq_ge_one_iff hK hB hD).mpr
        (show critDispSq K B
          ≤ v * v + (critDispSq K B - v * v) by grind)
    · have hD : 0 < v * v
          + (critDispSq K B - v * v) := by
        have := critDispSq_pos hK hB
        grind
      have hq : 1 ≤ qSq K B
          (v * v + (critDispSq K B - v * v)) :=
        (qSq_ge_one_iff hK hB hD).mpr
          (show critDispSq K B
            ≤ v * v + (critDispSq K B - v * v) by grind)
      exact (stable_all_iff hK hB hD).mpr hq

theorem exists_widthSq_min_above {K B v T : Rat}
    (hB : 0 < B) (hT : T < K) :
    ∃ w : Rat, 0 ≤ w
      ∧ T < minOmegaSq K B (v * v + w) := by
  refine ⟨B * B / (4 * (K - T)) + 1, ?_, ?_⟩
  · have hnn := div_nonneg_of_nonneg_of_pos
        (sq_nonneg B) (show (0:Rat) < 4 * (K - T) by grind)
    grind
  · have hD : 0 < v * v + (B * B / (4 * (K - T)) + 1) := by
      have hp : 0 < B * B / (4 * (K - T)) :=
        div_pos_of_pos_of_pos
          (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
      have hs := sq_nonneg v
      grind
    unfold minOmegaSq
    have hfrac : B * B
          / (4 * (v * v + (B * B / (4 * (K - T)) + 1)))
        < K - T := by
      rw [div_lt_iff_of_pos (by grind)]
      have hgt : B * B / (4 * (K - T))
          < v * v + (B * B / (4 * (K - T)) + 1) := by
        have hs := sq_nonneg v
        by_cases hv : v = 0
        · rw [hv]; grind
        · have hp := sq_pos_of_ne hv
          grind
      have h := (div_lt_iff_of_pos
        (show (0:Rat) < 4 * (K - T) by grind)).mp hgt
      grind
    grind

theorem exists_widthSq_peak_below {B v eps : Rat}
    (hB : 0 < B) (heps : 0 < eps) :
    ∃ w : Rat, 0 ≤ w
      ∧ peakK B (v * v + w) < eps := by
  refine ⟨B / (2 * eps) + 1, ?_, ?_⟩
  · have hnn := div_nonneg_of_nonneg_of_pos
        (show (0:Rat) ≤ B by grind)
        (show (0:Rat) < 2 * eps by grind)
    grind
  · have hD : 0 < v * v + (B / (2 * eps) + 1) := by
      have hp : 0 < B / (2 * eps) :=
        div_pos_of_pos_of_pos hB (by grind)
      have hs := sq_nonneg v
      grind
    unfold peakK
    rw [div_lt_iff_of_pos (by grind)]
    have hgt : B / (2 * eps)
        < v * v + (B / (2 * eps) + 1) := by
      by_cases hv : v = 0
      · rw [hv]; grind
      · have hp := sq_pos_of_ne hv
        grind
    have h := (div_lt_iff_of_pos
      (show (0:Rat) < 2 * eps by grind)).mp hgt
    grind

theorem exists_widthSq_growth_below {K B v eps : Rat}
    (hK : 0 < K) (hB : 0 < B) (heps : 0 < eps) :
    ∃ w : Rat, 0 ≤ w
      ∧ growthSq K B (v * v + w) < eps := by
  refine ⟨B * B / (4 * (K + eps)) + 1, ?_, ?_⟩
  · have hnn := div_nonneg_of_nonneg_of_pos
        (sq_nonneg B) (show (0:Rat) < 4 * (K + eps) by grind)
    grind
  · have hD : 0 < v * v + (B * B / (4 * (K + eps)) + 1) := by
      have hp : 0 < B * B / (4 * (K + eps)) :=
        div_pos_of_pos_of_pos
          (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
      have hs := sq_nonneg v
      grind
    unfold growthSq
    have hfrac : B * B
          / (4 * (v * v + (B * B / (4 * (K + eps)) + 1)))
        < K + eps := by
      rw [div_lt_iff_of_pos (by grind)]
      have hgt : B * B / (4 * (K + eps))
          < v * v + (B * B / (4 * (K + eps)) + 1) := by
        by_cases hv : v = 0
        · rw [hv]; grind
        · have hp := sq_pos_of_ne hv
          grind
      have h := (div_lt_iff_of_pos
        (show (0:Rat) < 4 * (K + eps) by grind)).mp hgt
      grind
    grind

theorem marginal_iff_widthSq {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B) (hv : 0 < v) :
    qSq K B (dispSq v sigma) = 1
      ↔ sigma * sigma = critWidthSq K B v := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  constructor
  · intro hq
    have hge : critDispSq K B ≤ dispSq v sigma :=
      (qSq_ge_one_iff hK hB hD).mp (by grind)
    have hle : dispSq v sigma ≤ critDispSq K B := by
      by_cases hc : critDispSq K B < dispSq v sigma
      · have hgt : 1 < qSq K B (dispSq v sigma) :=
          (qSq_gt_one_iff hK hB hD).mpr hc
        grind
      · grind
    unfold critWidthSq
    unfold dispSq at hge hle
    grind
  · intro hw
    have hDeq : dispSq v sigma = critDispSq K B := by
      unfold dispSq critWidthSq at *
      grind
    rw [hDeq]
    have hBB : B * B ≠ 0 := by
      have hp := sq_pos_of_ne (show B ≠ 0 by grind)
      grind
    unfold qSq critDispSq
    grind

theorem no_marginal_of_sharp_strict {K B v : Rat}
    (hK : 0 < K) (hB : 0 < B) (hv : 0 < v)
    (hsharp : 1 < qSq K B (v * v)) :
    critWidthSq K B v < 0
      ∧ ∀ sigma : Rat,
          qSq K B (dispSq v sigma) ≠ 1 := by
  have hD : 0 < v * v := sq_pos_of_ne (by grind)
  have hcrit : critDispSq K B < v * v :=
    (qSq_gt_one_iff hK hB hD).mp hsharp
  constructor
  · unfold critWidthSq; grind
  · intro sigma hq
    have hw := (marginal_iff_widthSq hK hB hv).mp hq
    have hs := sq_nonneg sigma
    unfold critWidthSq at hw
    grind

theorem peak_ne_zero {B D : Rat}
    (hB : 0 < B) (hD : 0 < D) :
    peakK B D ≠ 0 := by
  have h := peakK_pos hB hD
  grind

theorem min_lt_K {K B D : Rat}
    (hB : 0 < B) (hD : 0 < D) :
    minOmegaSq K B D < K := by
  unfold minOmegaSq
  have hp : 0 < B * B / (4 * D) :=
    div_pos_of_pos_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
  grind

theorem energyAt_pos {h drv E0 : Rat}
    (hfac : 0 < ampFactor h drv) (hE : 0 < E0)
    (n : Nat) : 0 < energyAt h drv E0 n := by
  unfold energyAt
  exact Rat.mul_pos (pow_pos_of_pos hfac n) hE

theorem driven_dispSq {v Dstar : Rat}
    (hD : v * v < Dstar) :
    ∃ w : Rat, 0 < w ∧ v * v + w = Dstar
      ∧ ∀ w' : Rat, v * v + w' = Dstar → w' = w := by
  refine ⟨Dstar - v * v, by grind, by grind, ?_⟩
  intro w' hw'
  grind

theorem driven_peak {B v p : Rat}
    (hB : 0 < B) (hp : 0 < p) :
    peakK B (recoveredDispSqPeak B p) = p
      ∧ (0 ≤ recoveredDispSqPeak B p - v * v
          ↔ v * v ≤ recoveredDispSqPeak B p)
      ∧ ∀ D : Rat, 0 < D → peakK B D = p →
          D = recoveredDispSqPeak B p := by
  refine ⟨?_, by grind, ?_⟩
  · unfold peakK recoveredDispSqPeak
    grind
  · intro D hD hpeak
    have h := recoveredDispSqPeak_peak
      (show B ≠ 0 by grind) (show D ≠ 0 by grind)
    rw [hpeak] at h
    grind

theorem driven_min {K B v m : Rat}
    (hB : 0 < B) (hm : m < K) :
    minOmegaSq K B (recoveredDispSqMin K B m) = m
      ∧ (0 ≤ recoveredDispSqMin K B m - v * v
          ↔ v * v ≤ recoveredDispSqMin K B m)
      ∧ ∀ D : Rat, 0 < D → minOmegaSq K B D = m →
          D = recoveredDispSqMin K B m := by
  have hD : 0 < recoveredDispSqMin K B m := by
    unfold recoveredDispSqMin
    exact div_pos_of_pos_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
  refine ⟨?_, by grind, ?_⟩
  · have hBB : B * B ≠ 0 := by
      have hp := sq_pos_of_ne (show B ≠ 0 by grind)
      grind
    unfold minOmegaSq recoveredDispSqMin
    grind
  · intro D hDpos hmin
    have h : recoveredDispSqMin K B (minOmegaSq K B D) = D :=
      recoveredDispSqMin_min
        (show B ≠ 0 by grind) (show D ≠ 0 by grind)
    rw [hmin] at h
    grind

theorem div_eq_iff_of_pos {a b c : Rat}
    (hc : 0 < c) : a / c = b ↔ a = b * c := by
  constructor
  · intro h
    have hmul := congrArg (fun x => x * c) h
    have e : a / c * c = a := by grind
    rw [e] at hmul
    exact hmul
  · intro h
    rw [h]
    grind


theorem driven_qSq {K B v q : Rat}
    (hK : 0 < K) (hB : 0 < B) (_hq : 0 < q) :
    qSq K B (q * B * B / (4 * K)) = q
      ∧ (0 ≤ q * B * B / (4 * K) - v * v
          ↔ v * v ≤ q * B * B / (4 * K))
      ∧ ∀ D : Rat, qSq K B D = q →
          D = q * B * B / (4 * K) := by
  refine ⟨?_, by grind, ?_⟩
  · have hBB : B * B ≠ 0 := by
      have hp := sq_pos_of_ne (show B ≠ 0 by grind)
      grind
    unfold qSq
    grind
  · intro D hqD
    unfold qSq at hqD
    have h := (div_eq_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))).mp hqD
    grind

/-! ## Attainment mains -/

/-- Main: tolerance_attainment. -/
theorem tolerance_attainment
    {K B v T eps h drv E0 : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (hT : T < K)
    (heps : 0 < eps)
    (hh : 0 < h)
    (hdrive : 0 < drv)
    (hE : 0 < E0)
    :
    (∃ w : Rat, 0 ≤ w
      ∧ 1 ≤ qSq K B (v * v + w))
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ T < minOmegaSq K B (v * v + w))
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ peakK B (v * v + w) < eps)
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ growthSq K B (v * v + w) < eps)
    ∧ (∃ n : Nat, T < energyAt h drv E0 n) := by
  obtain ⟨w1, hw1, hq1, _⟩ :=
    exists_widthSq_stable hK hB hv
  exact ⟨⟨w1, hw1, hq1⟩,
    exists_widthSq_min_above hB hT,
    exists_widthSq_peak_below hB heps,
    exists_widthSq_growth_below hK hB heps,
    energyAt_growth_exceeds hh hdrive hE⟩

/-- Main: finite_arrival_obstruction. -/
theorem finite_arrival_obstruction
    {K B v sigma h drv E0 : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (hsharp : 1 < qSq K B (v * v))
    (hfac : 0 < ampFactor h drv)
    (hE : 0 < E0)
    :
    (qSq K B (dispSq v sigma) = 1
      ↔ sigma * sigma = critWidthSq K B v)
    ∧ critWidthSq K B v < 0
    ∧ (∀ s : Rat, qSq K B (dispSq v s) ≠ 1)
    ∧ peakK B (dispSq v sigma) ≠ 0
    ∧ minOmegaSq K B (dispSq v sigma) < K
    ∧ (∀ n : Nat, 0 < energyAt h drv E0 n) := by
  have hno := no_marginal_of_sharp_strict
    hK hB hv hsharp
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  exact ⟨marginal_iff_widthSq hK hB hv,
    hno.1, hno.2, peak_ne_zero hB hD,
    min_lt_K hB hD,
    fun n => energyAt_pos hfac hE n⟩

/-- Admissible exact readouts recover a unique positive dispersion for each target.
A recovered dispersion represents a rational width only when its gap above
sharp dispersion is a rational square. -/
theorem driven_attainment
    {K B v p m q : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hp : 0 < p)
    (hm : m < K)
    (hq : 0 < q)
    :
    peakK B (recoveredDispSqPeak B p) = p
      ∧ minOmegaSq K B (recoveredDispSqMin K B m) = m
      ∧ qSq K B (q * B * B / (4 * K)) = q
      ∧ (0 ≤ recoveredDispSqPeak B p - v * v
          ↔ v * v ≤ recoveredDispSqPeak B p)
      ∧ (0 ≤ recoveredDispSqMin K B m - v * v
          ↔ v * v ≤ recoveredDispSqMin K B m)
      ∧ (0 ≤ q * B * B / (4 * K) - v * v
          ↔ v * v ≤ q * B * B / (4 * K))
      ∧ (∀ D : Rat, 0 < D → peakK B D = p →
          D = recoveredDispSqPeak B p)
      ∧ (∀ D : Rat, 0 < D → minOmegaSq K B D = m →
          D = recoveredDispSqMin K B m)
      ∧ (∀ D : Rat, qSq K B D = q →
          D = q * B * B / (4 * K)) := by
  have hpeak := driven_peak hB hp (v := v)
  have hmin := driven_min hB hm (v := v)
  have hqSq := driven_qSq hK hB hq (v := v)
  exact ⟨hpeak.1, hmin.1, hqSq.1,
    hpeak.2.1, hmin.2.1, hqSq.2.1,
    hpeak.2.2, hmin.2.2, hqSq.2.2⟩
