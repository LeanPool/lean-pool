/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Core
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScSwap
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper fluctuation bounds on bounded slope intervals

The two record regimes give the tail for shallow lattice slopes. A signed
coordinate swap handles steep slopes, and envelope comparison handles rounding.
Integrating the tail gives moment bounds and the power corollary (pl:773–842).
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology

private theorem upperTheorem_envelope_pos (μ : PtNorm 1) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : 1 ≤ s) (t : ℝ) : 0 < envelopeB μ ρ 1 s t :=
  (scaleRA_spec μ zero_lt_one (zero_lt_one.trans_le hs) t).1.trans_le
    (scaleRA_le_envelopeB μ hρ zero_lt_one hs t)

/-- **u:upper**, lattice-endpoint form: `t = y/n`. -/
theorem measure_abs_passageTime_sub_gt_le_envelopeB_of_inputs
    (h_upper_large_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
      ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
        UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_upper_bounded_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (_hX₀ : 1 ≤ X₀),
      ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → UpperRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨X₀, A₁, hX₀, hA₁, hlarge⟩ := h_upper_large_regime F hF P hP μ hμ ρ hρ hρ'
  obtain ⟨A₂, hA₂, hbounded⟩ := h_upper_bounded_regime F hF P hP μ hμ ρ hρ hρ' X₀ hX₀
  obtain ⟨C, hC, htail⟩ :=
    measure_abs_passageTime_sub_gt_le_envelopeB_of_upperCore F hF P hP μ hμ ρ hρ hρ'
      ⟨max A₁ A₂, hA₁.trans (le_max_left _ _), fun n A hn hA hrec y hy x hx => by
        by_cases h : X₀ ≤ x
        · exact hlarge n A hn ((le_max_left _ _).trans hA) hrec y hy x h
        · exact hbounded n A hn ((le_max_right _ _).trans hA) hrec y hy x hx (le_of_not_ge h)⟩
  let L := max 1 K
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hswap := timeConstant_swap F P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨D, hD, hrecip⟩ := envelopeB_reciprocal μ hswap hrefl hρ L
  let M := Real.sqrt L * D
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL) hD
  refine ⟨C * M, mul_pos hC (zero_lt_one.trans_le hM), ?_⟩
  intro n hn y hy x hx
  let t : ℝ := (y : ℝ) / n
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hfactor (B : ℝ) (hB : B ≤ M * envelopeB μ ρ 1 n t) :
      C * x ^ 2 * B ≤ C * M * x ^ 2 * envelopeB μ ρ 1 n t := by
    calc
      _ ≤ C * x ^ 2 * (M * envelopeB μ ρ 1 n t) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hC.le (sq_nonneg _))
      _ = _ := by ring
  by_cases hy₁ : |(y : ℝ)| ≤ n
  · have hB := le_mul_of_one_le_left (upperTheorem_envelope_pos μ hρ hn₁ t).le hM
    exact (measure_mono fun _ hω => (hfactor _ hB).trans_lt hω).trans (htail n hn y hy₁ x hx)
  · let m := y.natAbs
    have hmcast : (m : ℝ) = |(y : ℝ)| := scPair_cast_natAbs y
    have hnm : (n : ℝ) ≤ m := by rw [hmcast]; exact le_of_not_ge hy₁
    have hm₁ : 1 ≤ m := by exact_mod_cast hn₁.trans hnm
    have ht : |t| = (m : ℝ) / n := by dsimp [t]; rw [abs_div, abs_of_pos hn₀, hmcast]
    have ht₁ : 1 ≤ |t| := by rw [ht, le_div_iff₀ hn₀, one_mul]; exact hnm
    have htL : |t| ≤ L := by
      rw [ht, div_le_iff₀ hn₀, hmcast]
      exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn₀.le)
    have hlength : |t| * n = (m : ℝ) := by rw [ht, div_mul_cancel₀ _ hn₀.ne']
    have hinv : 1 / |t| = (n : ℝ) / m := by rw [ht, one_div_div]
    have hrec : envelopeB μ ρ 1 n (1 / |t|) ≤ D * envelopeB μ ρ 1 n t := by
      have h := (hrecip t (((div_le_one hL₀).2 hL).trans ht₁) htL 1 n zero_lt_one hn₁).2.2.2
      rcases abs_choice t with hsign | hsign
      · rwa [hsign]
      · rw [hsign, div_neg, scSwap_envelopeB_neg μ hrefl]
        exact h
    have hB : envelopeB μ ρ 1 m ((n : ℝ) / m) ≤ M * envelopeB μ ρ 1 n t := by
      rw [← hinv]
      calc
        _ ≤ Real.sqrt |t| * envelopeB μ ρ 1 n (1 / |t|) := by
          simpa only [hlength] using (envelopeB_time μ hρ hρ'.le zero_lt_one hn₁ ht₁ (1 / |t|)).2
        _ ≤ Real.sqrt L * envelopeB μ ρ 1 n (1 / |t|) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htL)
            (upperTheorem_envelope_pos μ hρ hn₁ _).le
        _ ≤ Real.sqrt L * (D * envelopeB μ ρ 1 n t) :=
          mul_le_mul_of_nonneg_left hrec (Real.sqrt_nonneg _)
        _ = _ := (mul_assoc ..).symm
    have htrialSlope : |((n : ℤ) : ℝ)| ≤ m := by rwa [Int.cast_natCast, abs_of_pos hn₀]
    have htrial := htail m hm₁ (n : ℤ) htrialSlope x hx
    simp only [Int.cast_natCast] at htrial
    rw [scPair_center_swap μ hswap hrefl n y hn hm₁,
      ← scPair_measure_tail_eq (scPair_identDistrib_swap hP n y)]
    exact (measure_mono fun _ hω => (hfactor _ hB).trans_lt hω).trans htrial

/-- u:upper in the profile form used by u:tube (pl:1236: "Repeat (u:pair), (u:cap), (u:extend)
with `x = Z = 1`, using Theorem u:upper"). -/
theorem exists_upperTailProfile_of_useful_of_inputs
    (h_upper_large_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
      ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
        UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_upper_bounded_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (_hX₀ : 1 ≤ X₀),
      ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → UpperRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      UpperTailProfile P μ ρ D 1 (fun s => 1 * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) := by
  obtain ⟨D, hD, htail⟩ := measure_abs_passageTime_sub_gt_le_envelopeB_of_inputs
    h_upper_large_regime h_upper_bounded_regime F hF P hP μ hμ ρ hρ hρ' 1
  refine ⟨D, hD, fun n _ s hs y hy v hv => ?_⟩
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hv₂ : v ≤ v ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hv) hv
  simp only [div_one, max_eq_right hv₂, one_mul]
  have hB := envelopeB_mono_amplitude μ hρ zero_lt_one
    (le_max_left 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) hs₁ ((y : ℝ) / s)
  let deviation (ω : Config 1) :=
    |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|
  have hsubset :
      {ω | D * v ^ 2 * envelopeB μ ρ (max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) s
          ((y : ℝ) / s) < deviation ω} ⊆
      {ω | D * v ^ 2 * envelopeB μ ρ 1 s ((y : ℝ) / s) < deviation ω} :=
    fun _ hω => (mul_le_mul_of_nonneg_left hB (mul_nonneg hD.le (sq_nonneg v))).trans_lt hω
  refine (measure_mono hsubset).trans ?_
  exact htail s hs y (by simpa only [one_mul] using hy) v hv

private theorem upperTheorem_round_slope_error (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℝ) * |(round ((n : ℝ) * t) : ℝ) / n - t| ≤ 1 / 2 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  calc
    (n : ℝ) * |(round ((n : ℝ) * t) : ℝ) / n - t| =
        |(round ((n : ℝ) * t) : ℝ) - n * t| := by
      have h : (n : ℝ) * ((round ((n : ℝ) * t) : ℝ) / n - t) =
          (round ((n : ℝ) * t) : ℝ) - n * t := by
        rw [mul_sub, mul_div_cancel₀ _ hn₀.ne']
      rw [← h, abs_mul, abs_of_nonneg hn₀.le]
    _ ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _

private theorem upperTheorem_abs_center_sub_le (μ : PtNorm 1) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    |(n : ℝ) * slopeCost μ ((round ((n : ℝ) * t) : ℝ) / n) - n * slopeCost μ t| ≤
      μ.val (pt2 0 1) / 2 := by
  let s : ℝ := (round ((n : ℝ) * t) : ℝ) / n
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  change |(n : ℝ) * slopeCost μ s - n * slopeCost μ t| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hn₀]
  calc
    (n : ℝ) * |slopeCost μ s - slopeCost μ t| ≤ n * (μ.val (pt2 0 1) * |s - t|) :=
      mul_le_mul_of_nonneg_left (abs_slopeCost_sub_le μ s t) hn₀
    _ = μ.val (pt2 0 1) * (n * |s - t|) := by ring
    _ ≤ μ.val (pt2 0 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (upperTheorem_round_slope_error n hn t) (apply_nonneg _ _)
    _ = _ := by ring

/-- **u:upper**, (u:tail) (pl:774–781). -/
theorem measure_abs_passageTime_round_sub_gt_le_envelopeB_of_inputs
    (h_upper_large_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
      ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
        UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_upper_bounded_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (_hX₀ : 1 ≤ X₀),
      ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → UpperRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_gt_le_envelopeB_of_inputs
    h_upper_large_regime h_upper_bounded_regime F hF P hP μ hμ ρ hρ hρ' (K + 1)
  obtain ⟨D, hD, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  obtain ⟨c, _, hc, _, hbounds⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' K
  let E := μ.val (pt2 0 1) / 2
  have hE : 0 ≤ E := div_nonneg (apply_nonneg _ _) (by norm_num)
  refine ⟨C * (D * (1 + 1 / c)) + E / c, by positivity, ?_⟩
  intro t ht n hn x hx
  let y := round ((n : ℝ) * t)
  let s : ℝ := (y : ℝ) / n
  let B := envelopeB μ ρ 1 n t
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : |(y : ℝ)| ≤ (K + 1) * n := by
    have herror : |(y : ℝ) - n * t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have ht' : |(n : ℝ) * t| ≤ K * n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_comm K]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    have h := (abs_sub_le (y : ℝ) (n * t) 0).trans
      (add_le_add herror (by simpa only [sub_zero] using ht'))
    rw [sub_zero] at h
    linarith only [h, hn₁]
  have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hcB : c ≤ B := by
    have h := (hbounds t ht 1 n le_rfl hn₁).1
    rw [one_pow, mul_one] at h
    exact (le_mul_of_one_le_right hc.le (Real.one_le_rpow hn₁ hρ.le)).trans h
  have hunit : 1 ≤ B / c := (le_div_iff₀ hc).2 (by simpa only [one_mul] using hcB)
  have hsqrt : Real.sqrt ((n : ℝ) * |s - t|) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((upperTheorem_round_slope_error n hn t).trans (by norm_num))
  have hBs : envelopeB μ ρ 1 n s ≤ (D * (1 + 1 / c)) * B := by
    calc
      envelopeB μ ρ 1 n s ≤ D * (B + 1 * Real.sqrt ((n : ℝ) * |s - t|)) :=
        hshift t s 1 n zero_lt_one hn₁
      _ ≤ D * (B + B / c) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsqrt.trans hunit)) hD.le
      _ = _ := by ring
  have hthreshold :
      C * x ^ 2 * envelopeB μ ρ 1 n s + E ≤
        (C * (D * (1 + 1 / c)) + E / c) * x ^ 2 * B := by
    have hEx : E ≤ E * (x ^ 2 * (B / c)) :=
      le_mul_of_one_le_right hE (one_le_mul_of_one_le_of_one_le hx₂ hunit)
    calc
      _ ≤ C * x ^ 2 * ((D * (1 + 1 / c)) * B) + E * (x ^ 2 * (B / c)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBs (mul_nonneg hC.le (sq_nonneg _))) hEx
      _ = _ := by ring
  refine (measure_mono ?_).trans (htail n hn y hy x hx)
  intro ω hω
  change _ < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t| at hω
  change C * x ^ 2 * envelopeB μ ρ 1 n s <
    |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ s|
  have htriangle := abs_sub_le (passageTime ω 0 (vtx n y) : ℝ)
    (n * slopeCost μ s) (n * slopeCost μ t)
  have herror : |(n : ℝ) * slopeCost μ s - n * slopeCost μ t| ≤ E :=
    upperTheorem_abs_center_sub_le μ n hn t
  exact lt_of_add_lt_add_right
    ((hthreshold.trans_lt hω).trans_le (htriangle.trans (add_le_add le_rfl herror)))

private theorem upperTheorem_shell_summable :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ)) := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 4 zero_lt_one)
  refine (h.mul_left (Real.exp 1)).congr fun m => ?_
  push_cast
  rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem upperTheorem_exists_shell (z : ℝ) :
    ∃ m : ℕ, z ≤ ((m : ℝ) + 1) ^ 2 ∧ (m = 0 ∨ (m : ℝ) ^ 2 < z) := by
  have hex : ∃ m : ℕ, z ≤ ((m : ℝ) + 1) ^ 2 := by
    obtain ⟨m, hm⟩ := exists_nat_ge z
    exact ⟨m, hm.trans (by nlinarith only [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, ?_⟩
  cases hm : m with
  | zero => exact Or.inl rfl
  | succ k =>
    have hk : k < Nat.find hex := by change k < m; omega
    have hlt := lt_of_not_ge (Nat.find_min hex hk)
    exact Or.inr (by simpa only [Nat.cast_succ] using hlt)

private theorem upperTheorem_lintegral_sq_le_shell_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (htail : ∀ x : ℝ, 1 ≤ x →
      P {ω | x ^ 2 < |Z ω|} ≤ ENNReal.ofReal (Real.exp (-x))) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) ≤
      ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))) := by
  let E (m : ℕ) := {ω | |Z ω| ≤ ((m : ℝ) + 1) ^ 2 ∧ (m = 0 ∨ (m : ℝ) ^ 2 < |Z ω|)}
  let W (m : ℕ) := ENNReal.ofReal (((m : ℝ) + 1) ^ 4)
  have habs : Measurable (fun ω => |Z ω|) := continuous_abs.measurable.comp hZ
  have hE (m : ℕ) : MeasurableSet (E m) := by
    by_cases hm : m = 0
    · simpa only [E, hm, true_or, and_true, Nat.cast_zero] using
        (measurableSet_le habs measurable_const :
          MeasurableSet {ω | |Z ω| ≤ ((0 : ℝ) + 1) ^ 2})
    · simp only [E, hm, false_or, Set.ofPred_and]
      exact (measurableSet_le habs measurable_const).inter
        (measurableSet_lt measurable_const habs)
  have hmeasure (m : ℕ) : P (E m) ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa only [Nat.cast_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, measure_univ]
        using (measure_mono (subset_univ (E 0)) : P (E 0) ≤ P univ)
    · exact (measure_mono (s := E m) (fun _ hω => hω.2.resolve_left hm.ne')).trans
        (htail m (by exact_mod_cast hm))
  have hpoint (ω : Ω) : ENNReal.ofReal (Z ω ^ 2) ≤
      ∑' m : ℕ, (E m).indicator (fun _ => W m) ω := by
    obtain ⟨m, hm₁, hm₂⟩ := upperTheorem_exists_shell |Z ω|
    have hm : ω ∈ E m := ⟨hm₁, hm₂⟩
    refine le_trans ?_ (le_tsum (f := fun i => (E i).indicator (fun _ => W i) ω) m)
    rw [Set.indicator_of_mem hm]
    apply ENNReal.ofReal_le_ofReal
    calc
      Z ω ^ 2 = |Z ω| ^ 2 := (sq_abs _).symm
      _ ≤ (((m : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm₁ 2
      _ = ((m : ℝ) + 1) ^ 4 := by ring
  calc
    _ ≤ ∫⁻ ω, ∑' m : ℕ, (E m).indicator (fun _ => W m) ω ∂P := lintegral_mono hpoint
    _ = ∑' m : ℕ, ∫⁻ ω, (E m).indicator (fun _ => W m) ω ∂P :=
      lintegral_tsum fun m => (measurable_const.indicator (hE m)).aemeasurable
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))) := by
      apply tsum_le_tsum
      intro m
      dsimp only
      rw [lintegral_indicator_const (hE m), ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (hmeasure m)
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    upperTheorem_shell_summable).symm

private theorem upperTheorem_moments_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Ω → ℝ}, Measurable X → ∀ {a b : ℝ}, 0 < b →
      (∀ x : ℝ, 1 ≤ x →
        P {ω | b * x ^ 2 < |X ω - a|} ≤ ENNReal.ofReal (Real.exp (-x))) →
      MemLp X 2 P ∧ evariance X P ≤ ENNReal.ofReal ((K * b) ^ 2) ∧
        (∫ ω, |X ω - a| ∂P) ≤ K * b := by
  let S := ∑' m : ℕ, ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨1 + S, by linarith only [hS], ?_⟩
  intro X hX a b hb htail
  let Z (ω : Ω) := (X ω - a) / b
  have hZ : Measurable Z := (hX.sub_const a).div_const b
  have hnormalized (x : ℝ) (hx : 1 ≤ x) :
      P {ω | x ^ 2 < |Z ω|} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_mono ?_).trans (htail x hx)
    intro ω hω
    change x ^ 2 < |(X ω - a) / b| at hω
    change b * x ^ 2 < |X ω - a|
    rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb, mul_comm] at hω
    exact hω
  have hsq := upperTheorem_lintegral_sq_le_shell_sum P hZ hnormalized
  change (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) ≤ ENNReal.ofReal S at hsq
  have hZsq : Integrable (fun ω => Z ω ^ 2) P :=
    ⟨(hZ.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (Z ω))).2
        (hsq.trans_lt ENNReal.ofReal_lt_top)⟩
  have hZ₂ : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hZsq
  have hZ₁ : Integrable Z P := hZ₂.integrable one_le_two
  have hrealSq : (∫ ω, Z ω ^ 2 ∂P) ≤ S := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (Z ω))
      (hZ.pow_const _).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq).trans_eq (ENNReal.toReal_ofReal hS)
  have hrecover : X = fun ω => b * Z ω + a := by
    funext ω
    dsimp only [Z]
    rw [mul_div_cancel₀ _ hb.ne', sub_add_cancel]
  have hX₂ : MemLp X 2 P := by
    rw [hrecover]
    exact (hZ₂.const_mul b).add (memLp_const a)
  refine ⟨hX₂, ?_, ?_⟩
  · rw [← ofReal_variance hX₂]
    apply ENNReal.ofReal_le_ofReal
    have hv : variance X P = b ^ 2 * variance Z P := by
      rw [hrecover, variance_add_const ((hZ.const_mul b).aestronglyMeasurable), variance_const_mul]
    rw [hv]
    have hvZ : variance Z P ≤ S :=
      (variance_le_expectation_sq hZ.aestronglyMeasurable).trans hrealSq
    calc
      b ^ 2 * variance Z P ≤ b ^ 2 * S := mul_le_mul_of_nonneg_left hvZ (sq_nonneg _)
      _ ≤ b ^ 2 * (1 + S) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hS, sq_nonneg S]) (sq_nonneg _)
      _ = _ := by ring
  · have hmean : (∫ ω, |Z ω| ∂P) ≤ 1 + S := by
      calc
        _ ≤ ∫ ω, 1 + Z ω ^ 2 ∂P :=
          integral_mono hZ₁.abs ((integrable_const 1).add hZsq)
            (fun ω => by nlinarith only [sq_nonneg (|Z ω| - 1 / 2), sq_abs (Z ω)])
        _ = 1 + ∫ ω, Z ω ^ 2 ∂P := by
          rw [integral_add (integrable_const 1) hZsq, integral_const, probReal_univ, one_smul]
        _ ≤ _ := add_le_add le_rfl hrealSq
    have habsX : (fun ω => |X ω - a|) = fun ω => b * |Z ω| := by
      conv_lhs => rw [hrecover]
      funext ω
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hb]
    rw [habsX, integral_const_mul, mul_comm (1 + S) b]
    exact mul_le_mul_of_nonneg_left hmean hb.le

/-- **u:upper**, integrated form (proof of u:power, pl:841: "integrate (u:tail)"). -/
theorem passageTime_moments_le_envelopeB_of_inputs
    (h_upper_large_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
      ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
        UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_upper_bounded_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (_hX₀ : 1 ≤ X₀),
      ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → UpperRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n →
      MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
      (∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)| ∂P) ≤
          C * envelopeB μ ρ 1 n ((y : ℝ) / n) ∧
      evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2) := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_gt_le_envelopeB_of_inputs
    h_upper_large_regime h_upper_bounded_regime F hF P hP μ hμ ρ hρ hρ' K
  obtain ⟨M, hM, hmom⟩ := upperTheorem_moments_of_tail P
  refine ⟨M * C, mul_pos hM hC, fun n hn y hy => ?_⟩
  let t : ℝ := (y : ℝ) / n
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hLp, hvar, hmean⟩ := hmom (a := n * slopeCost μ t)
    (measurable_passageTime_real 0 (vtx n y))
    (mul_pos hC (upperTheorem_envelope_pos μ hρ hn₁ t))
    (fun x hx => by rw [mul_right_comm C]; exact htail n hn y hy x hx)
  exact ⟨hLp, by simpa only [mul_assoc] using hmean, by simpa only [mul_assoc] using hvar⟩

private theorem upperTheorem_le_of_balance {s R p c : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hp : 1 < p) (hc : 0 < c) (h : s * (c * (R ^ 2 / s) ^ p) ≤ R) :
    R ≤ (1 / c ^ (2 * p - 1)⁻¹) * s ^ ((p - 1) / (2 * p - 1)) := by
  let q := 2 * p - 1
  have hq : 0 < q := by dsimp [q]; linarith only [hp]
  have hsp := Real.rpow_pos_of_pos hs p
  have hsplit : s ^ (p - 1) * s = s ^ p := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  rw [Real.div_rpow (sq_nonneg R) hs.le, ← Real.rpow_two, ← Real.rpow_mul hR.le] at h
  have hscaled : c * R ^ (2 * p) ≤ R * s ^ (p - 1) := by
    calc
      c * R ^ (2 * p) = (s ^ (p - 1) * s) * (c * (R ^ (2 * p) / s ^ p)) := by
        rw [hsplit]
        field_simp [hsp.ne']
      _ = s ^ (p - 1) * (s * (c * (R ^ (2 * p) / s ^ p))) := mul_assoc ..
      _ ≤ s ^ (p - 1) * R := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)
      _ = R * s ^ (p - 1) := mul_comm _ _
  have hqpow : R ^ q ≤ s ^ (p - 1) / c := by
    apply (le_div_iff₀ hc).2
    apply le_of_mul_le_mul_right _ hR
    calc
      R ^ q * c * R = c * R ^ (2 * p) := by
        rw [mul_right_comm, ← Real.rpow_add_one hR.ne']
        rw [show q + 1 = 2 * p by dsimp [q]; ring, mul_comm (R ^ (2 * p)) c]
      _ ≤ s ^ (p - 1) * R := by simpa only [mul_comm] using hscaled
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hR.le _) hqpow (inv_pos.mpr hq).le
  rw [Real.rpow_rpow_inv hR.le hq.ne', Real.div_rpow (Real.rpow_nonneg hs.le _) hc.le,
    ← Real.rpow_mul hs.le, ← div_eq_mul_inv] at hroot
  simpa only [q, div_eq_mul_inv, one_mul, mul_comm] using hroot

private theorem upperTheorem_envelopeB_le_rpow (μ : PtNorm 1) {ρ χ t₀ C : ℝ}
    (hρχ : ρ ≤ χ) (hC : 0 ≤ C)
    (hscale : ∀ s : ℝ, 1 ≤ s → scaleR μ s t₀ ≤ C * s ^ χ)
    {s : ℝ} (hs : 1 ≤ s) : envelopeB μ ρ 1 s t₀ ≤ C * s ^ χ := by
  have hspos := zero_lt_one.trans_le hs
  apply envelopeB_le_of_forall μ hs t₀
  intro m hm hms
  have hmpos := zero_lt_one.trans_le hm
  rw [scaleRA_one]
  calc
    (s / m) ^ ρ * scaleR μ m t₀ ≤ (s / m) ^ ρ * (C * m ^ χ) :=
      mul_le_mul_of_nonneg_left (hscale m hm) (Real.rpow_nonneg (div_nonneg hspos.le hmpos.le) _)
    _ = C * (s ^ ρ * m ^ (χ - ρ)) := by
      rw [Real.div_rpow hspos.le hmpos.le, Real.rpow_sub hmpos]
      ring
    _ ≤ C * (s ^ ρ * s ^ (χ - ρ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmpos.le hms (sub_nonneg.mpr hρχ))
          (Real.rpow_nonneg hspos.le _)) hC
    _ = C * s ^ χ := by rw [← Real.rpow_add hspos, add_sub_cancel]

private theorem upperTheorem_scaleR_le_rpow (μ : PtNorm 1) {t₀ c₀ u₀ p : ℝ}
    (hc₀ : 0 < c₀) (hu₀ : 0 < u₀) (hp : 1 < p)
    (hlow : ∀ u : ℝ, 0 < u → u ≤ u₀ → c₀ * u ^ p ≤ secondDiff μ t₀ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s → scaleR μ s t₀ ≤ B * s ^ ((p - 1) / (2 * p - 1)) := by
  let d := secondDiff μ t₀ u₀
  let B₁ := 1 / c₀ ^ (2 * p - 1)⁻¹
  let B₂ := u₀ / d
  have hd : 0 < d := (mul_pos hc₀ (Real.rpow_pos_of_pos hu₀ p)).trans_le (hlow u₀ hu₀ le_rfl)
  have hB₁ : 0 < B₁ := one_div_pos.mpr (Real.rpow_pos_of_pos hc₀ _)
  have hχ : 0 ≤ (p - 1) / (2 * p - 1) := div_nonneg (sub_nonneg.mpr hp.le) (by linarith)
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), fun s hs => ?_⟩
  have hs₀ := zero_lt_one.trans_le hs
  obtain ⟨hR, heq⟩ := scaleRA_spec μ zero_lt_one hs₀ t₀
  rw [scaleRA_one] at hR heq
  rw [one_pow, one_mul] at heq
  let R := scaleR μ s t₀
  let u := R ^ 2 / s
  have hu : 0 < u := div_pos (sq_pos_of_pos hR) hs₀
  have hsp := Real.one_le_rpow hs hχ
  change s * secondDiff μ t₀ u = R at heq
  by_cases hu' : u ≤ u₀
  · have h := mul_le_mul_of_nonneg_left (hlow u hu hu') hs₀.le
    rw [heq] at h
    exact (upperTheorem_le_of_balance hs₀ hR hp hc₀ h).trans
      (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (zero_le_one.trans hsp))
  · have hratio : 1 ≤ u / u₀ := (le_div_iff₀ hu₀).2 (by simpa only [one_mul] using le_of_not_ge hu')
    have h := secondDiff_div_le μ t₀ hu.le hratio
    rw [div_div_cancel₀ hu.ne'] at h
    have hg := (le_div_iff₀ (div_pos hu hu₀)).1 h
    have hprod : d * u ≤ secondDiff μ t₀ u * u₀ := by
      convert mul_le_mul_of_nonneg_right hg hu₀.le using 1
      · change d * u = d * (u / u₀) * u₀
        rw [mul_assoc, div_mul_cancel₀ _ hu₀.ne']
    have hsq : d * R ^ 2 ≤ R * u₀ := calc
      _ = s * (d * u) := by
        dsimp [u]
        rw [← mul_div_assoc, mul_comm s, div_mul_cancel₀ _ hs₀.ne']
      _ ≤ s * (secondDiff μ t₀ u * u₀) := mul_le_mul_of_nonneg_left hprod hs₀.le
      _ = R * u₀ := by rw [← mul_assoc, heq]
    have hsmall : R ≤ B₂ := by
      apply (le_div_iff₀ hd).2
      apply le_of_mul_le_mul_right _ hR
      calc
        R * d * R = d * R ^ 2 := by ring
        _ ≤ R * u₀ := hsq
        _ = u₀ * R := mul_comm _ _
    exact (hsmall.trans (le_max_right B₁ B₂)).trans
      (le_mul_of_one_le_right (hB₁.le.trans (le_max_left _ _)) hsp)

/-- Corollary u:power (pl:832–842). -/
theorem passageTime_sd_add_mean_le_of_secondDiff_ge_of_inputs
    (h_upper_large_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
      ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
        UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_upper_bounded_regime :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
      (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (X₀ : ℝ) (_hX₀ : 1 ≤ X₀),
      ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → UpperRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ c₀ u₀ p : ℝ) (hc₀ : 0 < c₀) (hu₀ : 0 < u₀)
    (hp : 1 < p) (hlow : ∀ u : ℝ, 0 < u → u ≤ u₀ → c₀ * u ^ p ≤ secondDiff μ t₀ u) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
      Real.sqrt (variance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P) +
          ((∫ ω, (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) ∂P) - n * slopeCost μ t) ≤
        C * ((n : ℝ) ^ ((p - 1) / (2 * p - 1)) + Real.sqrt (n * |t - t₀|)) := by
  let χ := (p - 1) / (2 * p - 1)
  let ρ := min χ (1 / 4)
  have hχ : 0 < χ := div_pos (sub_pos.mpr hp) (by linarith)
  have hρ : 0 < ρ := lt_min hχ (by norm_num)
  have hρ' : ρ < 1 / 2 := (min_le_right χ (1 / 4)).trans_lt (by norm_num)
  obtain ⟨B, hB, hscale⟩ := upperTheorem_scaleR_le_rpow μ hc₀ hu₀ hp hlow
  obtain ⟨S, hS, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_round_sub_gt_le_envelopeB_of_inputs
    h_upper_large_regime h_upper_bounded_regime F hF P hP μ hμ ρ hρ hρ' K
  obtain ⟨M, hM, hmom⟩ := upperTheorem_moments_of_tail P
  let L := max B 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2 * (M * C) * (S * L), by positivity, ?_⟩
  intro t ht n hn
  let X (ω : Config 1) := (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)
  let a := (n : ℝ) * slopeCost μ t
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hX : Measurable X := measurable_passageTime_real 0 _
  have hb : 0 < C * envelopeB μ ρ 1 n t := mul_pos hC (upperTheorem_envelope_pos μ hρ hn₁ t)
  obtain ⟨hLp, hvar, habs⟩ := hmom (a := a) hX hb
    (fun x hx => by rw [mul_right_comm C]; exact htail t ht n hn x hx)
  let b := M * (C * envelopeB μ ρ 1 n t)
  have hb₀ : 0 < b := mul_pos hM hb
  have hsd : Real.sqrt (variance X P) ≤ b := by
    have hvar' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar
    rw [← ofReal_variance hLp, ENNReal.toReal_ofReal (variance_nonneg _ _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at hvar'
    exact (Real.sqrt_le_sqrt hvar').trans_eq (Real.sqrt_sq hb₀.le)
  have hmean : (∫ ω, X ω ∂P) - a ≤ b := by
    have hi : Integrable (fun ω => X ω - a) P := (hLp.integrable one_le_two).sub (integrable_const
    a)
    calc
      _ = ∫ ω, (X ω - a) ∂P := by
        rw [integral_sub (hLp.integrable one_le_two) (integrable_const a),
          integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, |X ω - a| ∂P := integral_mono hi hi.abs (fun _ => le_abs_self _)
      _ ≤ b := habs
  have henv := upperTheorem_envelopeB_le_rpow μ (min_le_left χ (1 / 4)) hB.le hscale hn₁
  have hshift' := hshift t₀ t 1 n zero_lt_one hn₁
  rw [one_mul] at hshift'
  have hbound : envelopeB μ ρ 1 n t ≤ S * L * ((n : ℝ) ^ χ + Real.sqrt (n * |t - t₀|)) := by
    calc
      _ ≤ S * (envelopeB μ ρ 1 n t₀ + Real.sqrt (n * |t - t₀|)) := hshift'
      _ ≤ S * (L * (n : ℝ) ^ χ + L * Real.sqrt (n * |t - t₀|)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (henv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn₀.le _)))
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _))) hS.le
      _ = _ := by ring
  refine ⟨hLp, ?_⟩
  change Real.sqrt (variance X P) + ((∫ ω, X ω ∂P) - a) ≤ _
  calc
    _ ≤ b + b := add_le_add hsd hmean
    _ = 2 * (M * C) * envelopeB μ ρ 1 n t := by dsimp [b]; ring
    _ ≤ _ := by
      rw [mul_assoc (2 * (M * C))]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

end FPPCurvature

end
