/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepCases
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepColumns
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepShape
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw
import LeanPool.KPZDirectedLandscape.Identification.Existence.MetricComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Probabilities of the good events, and the choice of scales, in DZ Lemma 3.10

* `tailStep_good_tails`: `TailStepLGood ρ` fails with probability at most `c e^{-δ ρ^{3/2}}` under
  `dovFieldLaw P`, and `TailStepMGood ρ s t y b` fails with at most the same probability under
  every pre-landscape law `μ`, because it is a closed condition on the columns of `M` into `(y, 1)`,
  whose joint law is the directed landscape's;
* `tailStep_eventually_scale`: with `Λ = m`, `ρ = m^{2/3}`, the comparison error is at most `m`
  times the threshold profile for all large `m`.
-/

public section

open MeasureTheory Set Filter

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft

/-- **Tails of the good events.** -/
theorem tailStep_good_tails {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hM : MarginalFact P) {μ : FieldLaw} (hμ : IsDLLaw μ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ →
      (dovFieldLaw P : Measure Field) {L | ¬ TailStepLGood ρ L} ≤
        ENNReal.ofReal (c * Real.exp (-δ * ρ ^ ((3 : ℝ) / 2))) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ y b : ℝ,
        (μ : Measure Field) {M | ¬ TailStepMGood ρ s t y b M} ≤
          ENNReal.ofReal (c * Real.exp (-δ * ρ ^ ((3 : ℝ) / 2))) := by
  obtain ⟨c, δ, hc, hδ, Rg, -, -, htail, hshape⟩ := tailStep_dov_shape hP
  have hν := isDLLaw_dovFieldLaw_of_marginalFact P hP hM
  refine ⟨c, δ, hc, hδ, fun ρ hρ => ?_⟩
  have hL : (dovFieldLaw P : Measure Field) {L | ¬ TailStepLGood ρ L} ≤
      ENNReal.ofReal (c * Real.exp (-δ * ρ ^ ((3 : ℝ) / 2))) := by
    refine le_trans (measure_mono_ae ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (by positivity)).mpr (htail ρ hρ))
    filter_upwards [hshape, metric_composition_dovFieldLaw P hP] with K h1 h2 hbad
    by_contra hle
    refine hbad ⟨fun a b hab ha hb x w => (h1 a b hab ha hb x w).trans ?_, h2⟩
    exact mul_le_mul_of_nonneg_right (not_lt.mp hle) (tailStepErr_nonneg _ _ (sub_pos.mpr hab))
  refine ⟨hL, fun s t hs hst ht y b => le_trans ?_ hL⟩
  rcases ht.eq_or_lt with rfl | ht1
  · set Φ := fieldColumn s 1 hst y
    have hΦ : Measurable Φ := measurable_fieldColumn s 1 hst y
    have hS : MeasurableSet {C | TailStepColGood ρ s y C}ᶜ :=
      (isClosed_tailStepColGood ρ s y).measurableSet.compl
    calc (μ : Measure Field) {M | ¬ TailStepMGood ρ s 1 y b M} ≤
        (μ : Measure Field) (Φ ⁻¹' {C | TailStepColGood ρ s y C}ᶜ) :=
          measure_mono fun M hbad hgood =>
            hbad ⟨fun _ => hgood, fun _ h => absurd h (lt_irrefl _)⟩
      _ = (dovFieldLaw P : Measure Field) (Φ ⁻¹' {C | TailStepColGood ρ s y C}ᶜ) := by
          rw [← Measure.map_apply hΦ hS, ← Measure.map_apply hΦ hS, map_fieldColumn_eq hμ hν hst y]
      _ ≤ (dovFieldLaw P : Measure Field) {L | ¬ TailStepLGood ρ L} := by
        apply measure_mono
        intro K hK
        exact fun hgood => hK (tailStepColGood_of_lGood hgood hs hst y)
  · set Φ : Field → C(ℝ, ℝ) × C(ℝ, ℝ) :=
      fun K => (fieldColumn s 1 (hst.trans ht1) y K, fieldColumn t 1 ht1 y K)
    have hΦ : Measurable Φ :=
      (measurable_fieldColumn s 1 (hst.trans ht1) y).prodMk (measurable_fieldColumn t 1 ht1 y)
    set S := {p | TailStepPairGood ρ s t y b (tailStepRadius₂ ρ y b) p}
    have hS : MeasurableSet Sᶜ := (isClosed_tailStepPairGood ρ s t y b _).measurableSet.compl
    calc (μ : Measure Field) {M | ¬ TailStepMGood ρ s t y b M} ≤ (μ : Measure Field) (Φ ⁻¹' Sᶜ) :=
          measure_mono fun M hbad hgood =>
            hbad ⟨fun _ => And.left hgood, fun _ _ => hgood⟩
      _ = (dovFieldLaw P : Measure Field) (Φ ⁻¹' Sᶜ) := by
          rw [← Measure.map_apply hΦ hS, ← Measure.map_apply hΦ hS,
            tailStep_map_columnPair_eq hμ hν hst ht1 y]
      _ ≤ (dovFieldLaw P : Measure Field) {L | ¬ TailStepLGood ρ L} := by
        apply measure_mono
        intro K hK
        exact fun hgood => hK (tailStepPairGood_of_lGood hρ hgood hs hst ht1 y b)

/-- The localization radii grow at most quadratically in `m` for `Λ = m`, `0 ≤ ρ ≤ m`. -/
theorem tailStep_radii_le {α y : ℝ} (hα : 0 ≤ α) : ∃ K : ℝ, 1 ≤ K ∧ ∀ m ρ : ℝ, 1 ≤ m → 0 ≤ ρ →
    ρ ≤ m → 8 + 2 * (tailStepRadius α m ρ y + tailStepRadius₂ ρ y (tailStepRadius α m ρ y) + |y|) ≤
      K * m ^ 2 := by
  set B := 42 * (α + 713 + 2 * y ^ 2 + 80 * |y|) + 1
  have hy := abs_nonneg y
  have hB : 0 ≤ B := by positivity
  refine ⟨8 + 2 * (B + (B + |y| + 1 + (441 + 64 * (B + |y|))) + |y|), by linarith,
    fun m ρ hm hρ hρm => ?_⟩
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have h1 : 1 ≤ m ^ 2 := by linarith
  set b := tailStepRadius α m ρ y
  have hb : b ≤ B * m := by
    have e1 : ρ * (680 + 80 * |y|) ≤ m * (680 + 80 * |y|) :=
      mul_le_mul_of_nonneg_right hρm (by positivity)
    have e2 : α ≤ α * m := le_mul_of_one_le_right hα hm
    have e3 : 2 * y ^ 2 ≤ 2 * y ^ 2 * m := le_mul_of_one_le_right (by positivity) hm
    simp only [b, B, tailStepRadius]
    linarith
  have hbm : B * m ≤ B * m ^ 2 := mul_le_mul_of_nonneg_left hm2 hB
  have hym : |y| ≤ |y| * m := le_mul_of_one_le_right hy hm
  have hym2 : |y| ≤ |y| * m ^ 2 := le_mul_of_one_le_right hy h1
  have hb0 : 0 ≤ 441 + 64 * (B * m + |y| * m) := by positivity
  have hp : ρ * (441 + 64 * (b + |y|)) ≤ (441 + 64 * (B + |y|)) * m ^ 2 := by
    calc ρ * (441 + 64 * (b + |y|)) ≤ ρ * (441 + 64 * (B * m + |y| * m)) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ
      _ ≤ m * (441 + 64 * (B * m + |y| * m)) := mul_le_mul_of_nonneg_right hρm hb0
      _ = 441 * m + 64 * (B + |y|) * m ^ 2 := by ring
      _ ≤ _ := by linarith
  unfold tailStepRadius₂
  linarith

/-- **The choice of scales** `Λ = m`, `ρ = m^{2/3}`. -/
theorem tailStep_eventually_scale {α : ℝ} (hα : 0 ≤ α) (y : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 →
      tailStepBound (m ^ ((2 : ℝ) / 3)) y (tailStepRadius α m (m ^ ((2 : ℝ) / 3)) y) d ≤
        m * (1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3) := by
  obtain ⟨K, hK, hrad⟩ := tailStep_radii_le (y := y) hα
  have h6 : (0 : ℝ) < 1 / 6 := by norm_num
  have ho := (isLittleO_log_rpow_atTop h6).bound (by norm_num : (0 : ℝ) < 1 / 8)
  have hk := (tendsto_rpow_atTop h6).eventually_ge_atTop (4 * (Real.log K + 1))
  filter_upwards [ho, hk, eventually_ge_atTop 1] with m h1 h2 hm d hd hd1
  have hm0 : 0 < m := by linarith
  set ρ := m ^ ((2 : ℝ) / 3)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hm0.le _
  have hρm : ρ ≤ m := Real.rpow_le_self_of_one_le hm (by norm_num)
  have hb1 : 1 ≤ tailStepRadius α m ρ y := tailStepRadius_nonneg hα hm0.le hρ
  have hb₂ := tailStepRadius₂_ge (y := y) hρ (by linarith : 0 ≤ tailStepRadius α m ρ y)
  have hW := hrad m ρ hm hρ hρm
  unfold tailStepBound
  set W := tailStepRadius α m ρ y + tailStepRadius₂ ρ y (tailStepRadius α m ρ y) + |y|
  have hW0 : 0 ≤ W := by
    have := abs_nonneg y
    simp only [W]; linarith
  set q := m ^ ((1 : ℝ) / 6)
  have hq : 0 ≤ q := Real.rpow_nonneg hm0.le _
  have hlogm : Real.log m ≤ 1 / 8 * q := by
    rw [Real.norm_of_nonneg (Real.log_nonneg hm), Real.norm_of_nonneg hq] at h1
    exact h1
  have hlog : Real.log (8 + 2 * W) ≤ Real.log K + 2 * Real.log m := by
    refine (Real.log_le_log (by linarith) hW).trans (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    norm_num
  have hlog0 := tailStep_log_nonneg hW0
  have hsq : (Real.log (8 + 2 * W) + 1) ^ 2 ≤ (1 / 2 * q) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hpow : ρ * q ^ 2 = m := by
    simp only [ρ, q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
    norm_num
  have hcoef : 3 * (ρ * (Real.log (8 + 2 * W) + 1) ^ 2) ≤ m := by
    have := mul_le_mul_of_nonneg_left hsq hρ
    have e : ρ * (1 / 2 * q) ^ 2 = 1 / 4 * (ρ * q ^ 2) := by ring
    rw [e, hpow] at this
    linarith
  have hp0 : 0 ≤ (1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hd.le _)
  calc 3 * (ρ * tailStepErr d W) ≤ 3 * (ρ * ((Real.log (8 + 2 * W) + 1) ^ 2 *
        ((1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (tailStepErr_le_fine hd hd1 hW0) hρ) (by norm_num)
    _ = 3 * (ρ * (Real.log (8 + 2 * W) + 1) ^ 2) *
        ((1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3)) := by ring
    _ ≤ m * ((1 - Real.log d) ^ 2 * d ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_right hcoef hp0
    _ = _ := by ring

end KPZIdentification.DZ

end
