/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153ClockMoments
public import LeanPool.FixedTargetFourierLimits.C153PreparedRingSmoothingLink
public import LeanPool.FixedTargetFourierLimits.C153PMFMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C153 v0.11, Theorem 3, the endpoint error of the centrally prepared clock. -/

@[expose] public section

open MeasureTheory
open scoped NNReal
open C153.FiniteSampleCH C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK
open C153.PoissonRounding C153.IntegerSmoothing C153.PMFMoments

namespace C153.PreparedRing

private theorem clockRate_eq_natCast (q n : ℕ) :
    clockRate q n = ((n * q : ℕ) : ℝ≥0) := by
  apply Subtype.ext
  change (n : ℝ) * q = ((n * q : ℕ) : ℝ)
  exact (Nat.cast_mul n q).symm

private theorem roundingDefect_eq_clockOffset {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    roundingDefect hq n k = clockOffset q n k := by
  simp only [roundingDefect, wraps, center, clockOffset, add_comm k]

private theorem defect_measure {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (roundingDefectLaw hq n).toMeasure = Measure.map (clockOffset q n)
      (ProbabilityTheory.poissonMeasure ((n * q : ℕ) : ℝ≥0)) := by
  unfold roundingDefectLaw
  rw [← PMF.toMeasure_map (f := roundingDefect hq n) (poissonPMF (clockRate q n))
    (measurable_of_countable _), poissonPMF, Measure.toPMF_toMeasure, clockRate_eq_natCast]
  congr 1
  exact funext (roundingDefect_eq_clockOffset hq n)

private theorem defect_sq_integrable {q : ℕ} (hq : 0 < q) (ho : Odd q) (n : ℕ) :
    Integrable (fun a : ℤ => (a : ℝ) ^ 2) (roundingDefectLaw hq n).toMeasure := by
  rw [defect_measure]
  apply (integrable_map_measure (measurable_of_countable
    (fun a : ℤ => (a : ℝ) ^ 2)).aestronglyMeasurable
    (measurable_of_countable (clockOffset q n)).aemeasurable).mpr
  exact clockOffset_square_integrable q n ho

private theorem defect_integral_eq {q : ℕ} (hq : 0 < q) (n : ℕ) (f : ℤ → ℝ) :
    (∫ a, f a ∂(roundingDefectLaw hq n).toMeasure) =
    ∫ k, f (clockOffset q n k) ∂ProbabilityTheory.poissonMeasure ((n * q : ℕ) : ℝ≥0) := by
  rw [defect_measure, integral_map (measurable_of_countable (clockOffset q n)).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

/-- The exact printed endpoint bound for the autonomous range-one ring. The
physical model has the same deterministic preparation at every observation. -/
theorem prepared_autonomous_ring {q : ℕ} (hq : 0 < q) (hq3 : 3 ≤ q) (ho : Odd q)
    (D : ℝ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) :
    tvDistance (physicalTimeLaw (model hq D hD.le) n) (noisyShiftLaw D hD.le n) ≤
      43 / (9 * (q : ℝ) * Real.sqrt (D * n)) + 2 / (D * q) := by
  let p := roundingDefectLaw hq n
  let μ (a : ℤ) : ℝ := (p a).toReal
  let t := noiseRate D hD.le n
  have ht : 0 < (t : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hD
  have hi₂ := defect_sq_integrable hq ho n
  have hi₁ := integrable_of_sq p (fun a : ℤ => (a : ℝ)) hi₂
  have hsum₂ : Summable (fun a : ℤ => μ a * (a : ℝ) ^ 2) := by
    simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using
      summable_abs_moment p (fun a : ℤ => (a : ℝ) ^ 2) hi₂
  have he₁ : (∑' a : ℤ, μ a * (a : ℝ)) = ∫ a : ℤ, (a : ℝ) ∂p.toMeasure :=
    (PMF.integral_eq_tsum p (fun a : ℤ => (a : ℝ)) hi₁).symm
  have he₂ : (∑' a : ℤ, μ a * (a : ℝ) ^ 2) = ∫ a : ℤ, (a : ℝ) ^ 2 ∂p.toMeasure :=
    (PMF.integral_eq_tsum p (fun a : ℤ => (a : ℝ) ^ 2) hi₂).symm
  have hm₁ : |∑' a : ℤ, μ a * (a : ℝ)| ≤ 86 / (9 * (q : ℝ)) := by
    rw [he₁, defect_integral_eq hq n]
    exact (preparedClock_moments q n ho hn).1
  have hm₂ : (∑' a : ℤ, μ a * (a : ℝ) ^ 2) ≤ 4 * (n : ℝ) / (q : ℝ) := by
    rw [he₂, defect_integral_eq hq n]
    exact (preparedClock_moments q n ho hn).2
  have h := tv_mix_shift_skellam μ t ht (n : ℤ) (roundingDefectLaw_mass_hasSum_one hq n)
    (fun _ => ENNReal.toReal_nonneg) hsum₂
  rw [physicalTimeLaw_tv_eq_skellam_mixture hq D hD.le n]
  refine h.trans ((add_le_add
    (div_le_div_of_nonneg_right hm₁ (by positivity))
    (div_le_div_of_nonneg_right hm₂ (by positivity))).trans_eq ?_)
  change 86 / (9 * (q : ℝ)) / (2 * Real.sqrt ((n : ℝ) * D)) +
      (4 * (n : ℝ) / (q : ℝ)) / (2 * ((n : ℝ) * D)) = _
  rw [mul_comm (n : ℝ) D]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hq3)).ne'
  have hs : Real.sqrt (D * n) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hD (Nat.cast_pos.mpr hn))).ne'
  field_simp [hn', hq', hD.ne', hs]
  ring

/-- A single literal range-one ring gives the printed bound for every positive
integer time. The phase-transition rates and one-time preparation are explicit. -/
theorem prepared_autonomous_ring_endpoint {q : ℕ} (hq3 : 3 ≤ q) (ho : Odd q)
    (D : ℝ) (hD : 0 < D) :
    ∃ m : Model q 1,
      (∀ (a b : Fin q) (r : ℤ),
        m.rates a b r =
          (if a.val = (b.val + 1) % q ∧ r = (if b.val + 1 = q then 1 else 0)
            then (q : ℝ) else 0) +
          (if a = b ∧ r = 1 then D else 0) + (if a = b ∧ r = -1 then D else 0)) ∧
      (∀ b : Fin q, m.preparation b = if b.val = (q - 1) / 2 then 1 else 0) ∧
      ∀ n : ℕ, 0 < n →
        tvDistance (physicalTimeLaw m n) (noisyShiftLaw D hD.le n) ≤
          43 / (9 * (q : ℝ) * Real.sqrt (D * n)) + 2 / (D * q) := by
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 3) hq3
  refine ⟨model hq D hD.le, ?_, ?_, prepared_autonomous_ring hq hq3 ho D hD⟩
  · intro a b r
    have ha : a = advance hq b 1 ↔ a.val = (b.val + 1) % q :=
      Fin.ext_iff
    change ringRates hq D a b r = _
    simp only [ringRates, ha, wraps_one hq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  · intro b
    change (if b = center hq then (1 : ℝ) else 0) = _
    simp only [Fin.ext_iff, center]

end C153.PreparedRing
