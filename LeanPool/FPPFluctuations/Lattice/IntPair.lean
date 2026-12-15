/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pair error in intrinsic coordinates

The free passage-time tail in intrinsic coordinates (`intrinsic.tex`, lines 223–229)
follows from the central tail and the time and slope comparisons of the envelope.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem intPair_envelope_time (μ : PtNorm 1) {m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) :
    envelopeB μ (1 / 10) 1 m t ≤ intTimeFactor (m / n) * envelopeB μ (1 / 10) 1 n t := by
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) ≤ 1 / 2 := by norm_num
  have hm₀ := zero_lt_one.trans_le hm
  have hn₀ := zero_lt_one.trans_le hn
  by_cases hr : m / n ≤ 1
  · have hmn : m ≤ n := by simpa only [one_mul] using (div_le_iff₀ hn₀).1 hr
    have hratio : 1 ≤ n / m := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hmn)
    have htime := (envelopeB_time μ hρ hρ' zero_lt_one hm hratio t).1
    rw [div_mul_cancel₀ _ hm₀.ne'] at htime
    have hcancel : (m / n) * (n / m) = 1 := by field_simp
    have hpow : (m / n) ^ (1 / 10 : ℝ) * (n / m) ^ (1 / 10 : ℝ) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hm₀.le hn₀.le) (div_nonneg hn₀.le hm₀.le),
        hcancel, Real.one_rpow]
    have h := mul_le_mul_of_nonneg_left htime
      (Real.rpow_nonneg (div_nonneg hm₀.le hn₀.le) (1 / 10 : ℝ))
    rw [← mul_assoc, hpow, one_mul] at h
    simpa only [intTimeFactor, ite_eq_left hr] using h
  · have htime := (envelopeB_time μ hρ hρ' zero_lt_one hn (le_of_not_ge hr) t).2
    rw [div_mul_cancel₀ _ hn₀.ne'] at htime
    simpa only [intTimeFactor, ite_eq_right hr] using htime

private theorem intPair_sqrt_le {w q d : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w ≤ q ^ 2) :
    Real.sqrt |d| ≤ q * Real.sqrt |d / w| := by
  have hfactor : w * |d / w| = |d| := by
    rw [abs_div, abs_of_pos hw, mul_div_cancel₀ _ hw.ne']
  have hroot : Real.sqrt w ≤ q := (Real.sqrt_le_sqrt hwq).trans_eq (Real.sqrt_sq hq.le)
  rw [← hfactor, Real.sqrt_mul hw.le]
  exact mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

/-- The intrinsic pair estimate, given Theorem A's central tail at lattice slopes. -/
theorem int_pair_tail_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
        P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨D, hD, htail⟩ :=
    h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half F _hexp _hatom P _hP μ _hμ
      (1 / 10) hρ hρ'
  obtain ⟨S, hS, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  intro K hK
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨D * S * K, mul_pos (mul_pos hD hS) hK₀, ?_⟩
  intro t _ht n hn q w hq hw hB hwq a i m hm j hj v hv
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm₀ := zero_lt_one.trans_le hm₁
  have hn₀ := zero_lt_one.trans_le hn₁
  have hj' : |(j : ℝ)| ≤ 2 * m :=
    (div_le_iff₀ hm₀).1 (by simpa only [abs_div, abs_of_pos hm₀] using hj)
  have hdeviation : (m : ℝ) * |(j : ℝ) / m - t| = |(j : ℝ) - t * m| := by
    rw [← abs_of_pos hm₀, ← abs_mul, abs_of_pos hm₀, mul_sub, mul_div_cancel₀ _ hm₀.ne',
      mul_comm (m : ℝ) t]
  let R := intTimeFactor ((m : ℝ) / n)
  let X := Real.sqrt (|((j : ℝ) - t * m) / w|)
  have hR : 0 ≤ R := by
    dsimp only [R, intTimeFactor]
    split
    · exact Real.rpow_nonneg (div_nonneg hm₀.le hn₀.le) _
    · exact Real.sqrt_nonneg _
  have htime : envelopeB μ (1 / 10) 1 m t ≤ R * (K * q) :=
    (intPair_envelope_time μ hm₁ hn₁ t).trans (mul_le_mul_of_nonneg_left hB hR)
  have hlag : Real.sqrt |(j : ℝ) - t * m| ≤ (K * q) * X :=
    (intPair_sqrt_le hw hq hwq).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq.le hK) (Real.sqrt_nonneg _))
  have hscale : envelopeB μ (1 / 10) 1 m ((j : ℝ) / m) ≤ S * (K * q * (R + X)) := by
    have h := hshift t ((j : ℝ) / m) 1 m zero_lt_one hm₁
    rw [one_mul, hdeviation] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add htime hlag) hS.le).trans_eq ?_)
    ring
  have hthreshold : D * v ^ 2 * envelopeB μ (1 / 10) 1 m ((j : ℝ) / m) ≤
      (D * S * K) * q * v ^ 2 * (R + X) := by
    refine (mul_le_mul_of_nonneg_left hscale (mul_nonneg hD.le (sq_nonneg v))).trans_eq ?_
    ring
  change P {ω | (D * S * K) * q * v ^ 2 * (R + X) <
    |(passageTime ω (vtx a i) (vtx a i + vtx m j) : ℝ) - m * slopeCost μ ((j : ℝ) / m)|} ≤ _
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate _hP (vtx a i) (vtx m j))]
  refine (measure_mono ?_).trans (htail m hm j hj' v hv)
  intro ω hω
  exact hthreshold.trans_lt hω

end FPPLattice

end
