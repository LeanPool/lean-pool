/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Admissibility of the aperture tail parameter

The trial bound is preserved when the parameter increases, and holds at the infimum
of the admissible parameters. The exponent on the second term permits the constant
to be brought outside the aperture scale.
-/

public section

namespace FPPLattice

open MeasureTheory Filter Set CurvatureVariance
open scoped ENNReal Topology

private theorem apertureQ_mono_z (t₀ s t : ℝ) (hs : 0 ≤ s) {z z' : ℝ}
    (hz : 0 ≤ z) (hzz' : z ≤ z') : apertureQ t₀ s t z ≤ apertureQ t₀ s t z' := by
  unfold apertureQ
  exact add_le_add (mul_le_mul_of_nonneg_left hzz' (Real.rpow_nonneg hs _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzz' (by norm_num)) (by positivity))

theorem IsApertureAdmissible.mono {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ} {s : ℕ}
    {a a' : ℝ} (h : IsApertureAdmissible P μ t₀ s a) (haa' : a ≤ a') :
    IsApertureAdmissible P μ t₀ s a' := by
  refine ⟨h.1.trans haa', fun y hy x hx => (measure_mono ?_).trans (h.2 y hy x hx)⟩
  intro ω hω
  exact lt_of_le_of_lt (apertureQ_mono_z _ _ _ (Nat.cast_nonneg _)
    (mul_nonneg (by linarith only [h.1]) (by linarith only [hx]))
    (mul_le_mul_of_nonneg_right haa' (by linarith only [hx]))) hω

/-- "The infimum is admissible by continuity from below of probabilities" (l.323). -/
theorem isApertureAdmissible_apertureA (P : Measure (Config 1))
    (μ : PtNorm 1) (t₀ : ℝ) (s : ℕ) (_hs : 1 ≤ s)
    (hne : ∃ a, IsApertureAdmissible P μ t₀ s a) :
    IsApertureAdmissible P μ t₀ s (apertureA P μ t₀ s) := by
  let A := apertureA P μ t₀ s
  have hne' : {a | IsApertureAdmissible P μ t₀ s a}.Nonempty := hne
  have hA : 1 ≤ A := le_csInf hne' fun a ha => ha.1
  refine ⟨hA, fun y hy x hx => ?_⟩
  let a (k : ℕ) := A + 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : IsApertureAdmissible P μ t₀ s (a k) := by
    obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne' (show A < a k by
      exact lt_add_of_pos_right _ (by positivity))
    exact IsApertureAdmissible.mono hb hba.le
  let q (b : ℝ) := apertureQ t₀ s ((y : ℝ) / s) (b * x)
  have hq : Tendsto (fun k => q (a k)) atTop (𝓝 (q A)) := by
    have hlim : Tendsto a atTop (𝓝 A) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : ContinuousAt q A := by
      unfold q apertureQ
      have hb : ContinuousAt (fun b : ℝ => b * x) A := continuousAt_id.mul continuousAt_const
      exact (continuousAt_const.mul hb).add
        (continuousAt_const.mul (hb.rpow_const (Or.inr (by norm_num))))
    exact hc.tendsto.comp hlim
  let X (ω : Config 1) := |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|
  let bad (k : ℕ) := {ω | q (a k) < X ω}
  have hmono : Monotone bad := by
    intro i j hij ω hω
    have hji : a j ≤ a i := by
      dsimp [a]
      gcongr
    have hax : 0 ≤ a j * x := mul_nonneg (by linarith only [(ha j).1]) (by linarith only [hx])
    exact lt_of_le_of_lt (apertureQ_mono_z _ _ _ (Nat.cast_nonneg _) hax
      (mul_le_mul_of_nonneg_right hji (by linarith only [hx]))) hω
  have hsub : {ω | q A < X ω} ⊆ ⋃ k, bad k := by
    intro ω hω
    obtain ⟨k, hk⟩ := (hq.eventually (gt_mem_nhds hω)).exists
    exact mem_iUnion.mpr ⟨k, hk⟩
  change P {ω | q A < X ω} ≤ _
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => (ha k).2 y hy x hx

/-- Bounded tail parameters give Theorem `main` (aperture.tex l.649, "Equation (trial) is then
(goal) after a constant adjustment"). -/
theorem measure_abs_passageTime_sub_gt_le_of_isApertureAdmissible (P : Measure (Config 1))
    (μ : PtNorm 1) (t₀ A : ℝ) (hA : 1 ≤ A)
    (h : ∀ s : ℕ, 1 ≤ s → IsApertureAdmissible P μ t₀ s A) :
    ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | A * ((n : ℝ) ^ ((1 : ℝ) / 3) * x +
            (n : ℝ) ^ ((8 : ℝ) / 15) * |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  intro n hn y hy x hx
  refine (measure_mono ?_).trans ((h n hn).2 y hy x hx)
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hpow : A ^ ((7 : ℝ) / 10) ≤ A := by
    calc
      _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A := Real.rpow_one A
  unfold apertureQ
  rw [Real.mul_rpow hA0 hx0]
  have hcoeff : 0 ≤ (n : ℝ) ^ ((8 : ℝ) / 15) *
      |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10) := by positivity
  rw [mul_add]
  calc
    _ = A * ((n : ℝ) ^ ((1 : ℝ) / 3) * x) +
        A ^ ((7 : ℝ) / 10) * ((n : ℝ) ^ ((8 : ℝ) / 15) *
          |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hpow hcoeff) _

end FPPLattice
