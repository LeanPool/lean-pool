/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal.Miss
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic.HitCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! Pairwise independent nearby hits force a hit at the limit. Stationarity in
the enlarged terminal window supplies the uniform lower bound used in
intrinsic.tex, lines 451–452. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace FPPLattice

private theorem int_ae_hit_every_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hind : Pairwise fun i j => P (A i ∩ A j) = P (A i) * P (A j))
    {p : ℝ≥0∞} (hp : p ≠ 0) (hlower : ∀ i, p ≤ P (A i)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ i ≥ k, ω ∈ A i := by
  classical
  refine ae_all_iff.mpr fun k => ae_iff.mpr ?_
  let M := {ω | ¬ ∃ i ≥ k, ω ∈ A i}
  change P M = 0
  by_contra hM
  let C := ENNReal.ofReal (1 / (P M).toReal)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hp (b := C) ENNReal.ofReal_ne_top
  let B (i : Fin n) := A (k + i)
  have hB (i : Fin n) : MeasurableSet (B i) := hA _
  have hmean := int_lintegral_hit_count_le P B hB (by
    intro i j hij
    apply hind
    intro h
    exact hij (Fin.ext (Nat.add_left_cancel h))) M
    (bot_lt_iff_ne_bot.mpr hM) (fun i ω hω hi => hω ⟨k + i, Nat.le_add_right k i, hi⟩)
  have hsum : (∫⁻ ω, ENNReal.ofReal (∑ i, (B i).indicator (fun _ => (1 : ℝ)) ω) ∂P)
      = ∑ i, P (B i) := by
    calc
      _ = ∫⁻ ω, ∑ i, (B i).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
        apply lintegral_congr
        intro ω
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) ω]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ω ∈ B i <;> simp [hi]
      _ = _ := by
        rw [lintegral_finsetSum (f := fun i => (B i).indicator (1 : Ω → ℝ≥0∞)) _
          (fun i _ => (measurable_const : Measurable (1 : Ω → ℝ≥0∞)).indicator (hB i))]
        exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hB i)
  rw [hsum] at hmean
  have hle : (n : ℝ≥0∞) * p ≤ ∑ i, P (B i) := by
    calc
      _ = ∑ _ : Fin n, p := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlower (k + i)
  exact (not_lt_of_ge (hle.trans hmean)) hn

private theorem int_translate_tilted_reach (E : intEpiSpace) (x y γ d : ℝ)
    (h : intEpiReach E x y (γ * (y - x))) :
    intEpiReach (intTranslateEpi d E) (x + d) (y + d) (γ * ((y + d) - (x + d))) := by
  have heq : y + d - (x + d) = y - x := by ring
  rw [heq, intEpiReach, int_translateEpi_carrier]
  exact ⟨↑((x, y, γ * (y - x)) : ℝ × ℝ × ℝ), h, rfl⟩

private theorem int_zero_point_hit_le_translated_window
    (P : Measure intEpiSpace) (γ x e f d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hstat : P.map (intTranslateEpi d) = P) :
    P {E : intEpiSpace | x ∈ intZeroProjection E (Icc e f) γ} ≤
      P {E : intEpiSpace | x + d ∈ intZeroProjection E (Icc (e - 1) (f + 1)) γ} := by
  let B := {E : intEpiSpace | x + d ∈ intZeroProjection E (Icc (e - 1) (f + 1)) γ}
  have hB : MeasurableSet B := by
    rw [show B = _ from int_zero_projection_point_eq_hit _ _ _]
    exact (int_isClosed_epiHit isCompact_Icc isCompact_Icc γ 0).measurableSet
  have hmap := Measure.map_apply (μ := P) (int_continuous_translateEpi d).measurable hB
  rw [hstat] at hmap
  change _ ≤ P B
  rw [hmap]
  apply measure_mono
  rintro E ⟨y, hy, hxy⟩
  exact ⟨y + d, ⟨by linarith only [hy.1, hd₀], by linarith only [hy.2, hd₁]⟩,
    int_translate_tilted_reach E x y γ d hxy⟩

private theorem int_pairwise_zero_point_hits
    (P : Measure intEpiSpace) (γ e f : ℝ)
    (hind : ∀ a b c d : ℝ, a ≤ b → b < c → c ≤ d →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      P (A ∩ B) = P A * P B)
    {u : ℕ → ℝ} (hu : Function.Injective u) :
    Pairwise fun i j =>
      let A := {E : intEpiSpace | u i ∈ intZeroProjection E (Icc e f) γ}
      let B := {E : intEpiSpace | u j ∈ intZeroProjection E (Icc e f) γ}
      P (A ∩ B) = P A * P B := by
  intro i j hij
  dsimp only
  rw [int_zero_projection_point_eq_hit (u i), int_zero_projection_point_eq_hit (u j)]
  rcases lt_or_gt_of_ne (fun h => hij (hu h)) with h | h
  · exact hind _ _ _ _ le_rfl h le_rfl
  · rw [inter_comm, mul_comm]
    exact hind _ _ _ _ le_rfl h le_rfl

/-- Each deterministic starting point has zero hit probability for a compact terminal interval. -/
theorem int_zero_projection_point_null
    (P : Measure intEpiSpace) [IsProbabilityMeasure P] (γ : ℝ)
    (hstat : ∀ d : ℝ, P.map (intTranslateEpi d) = P)
    (hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      P (intMiss U) * P (intMiss V) ≤ P (intMiss (U ∪ V)))
    (hind : ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      P (A ∩ B) = P A * P B)
    (hno : ∀ x y : ℝ, ¬ ∀ᵐ E ∂P, intEpiReach E x y (γ * (y - x)))
    (x e f : ℝ) :
    P {E : intEpiSpace | x ∈ intZeroProjection E (Icc e f) γ} = 0 := by
  by_cases hef : e ≤ f
  · by_contra hp
    let r (n : ℕ) : ℝ := 1 / (n + 1)
    let u (n : ℕ) := x + r n
    let Y := Icc (e - 1) (f + 1)
    let A (i : ℕ) := {E : intEpiSpace | u i ∈ intZeroProjection E Y γ}
    have hr₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr₁ (n : ℕ) : r n ≤ 1 := by
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    have hu : StrictAnti u := by
      intro i j hij
      apply add_lt_add_right
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij)
    have hlim : Tendsto u atTop (𝓝 x) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hA (i : ℕ) : MeasurableSet (A i) := by
      change MeasurableSet {E : intEpiSpace | u i ∈ intZeroProjection E Y γ}
      rw [int_zero_projection_point_eq_hit]
      exact (int_isClosed_epiHit isCompact_Icc isCompact_Icc γ 0).measurableSet
    have hYle : e - 1 ≤ f + 1 := by linarith only [hef]
    have hindA := int_pairwise_zero_point_hits P γ _ _
      (fun a b c d hab hbc hcd => hind a b c d _ _ hab hbc hcd hYle) hu.injective
    have htail := int_ae_hit_every_tail P A hA hindA hp (fun i =>
      int_zero_point_hit_le_translated_window P γ x e f (r i) (hr₀ i).le (hr₁ i) (hstat _))
    have hae : ∀ᵐ E ∂P, x ∈ intZeroProjection E Y γ := by
      filter_upwards [htail] with E hE
      apply (int_isClosed_zeroProjection E Y isCompact_Icc γ).mem_of_frequently_of_tendsto ?_ hlim
      rw [frequently_atTop]
      exact hE
    exact (int_positive_zero_projection_point_miss P x γ hpos (hno x) Y isCompact_Icc).ne'
      (ae_iff.mp hae)
  · have hempty : Icc e f = ∅ := Icc_eq_empty hef
    simp [hempty, intZeroProjection]

end FPPLattice
