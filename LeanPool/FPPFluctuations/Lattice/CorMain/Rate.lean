/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.CorSavings
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp

/-! Interpolation of the rate witness on a common small-secant interval. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_main_exists_rate_of_endpoint (P : Measure (Config 1)) (μ : PtNorm 1)
    (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) {A aMax q u : ℝ}
    (hu : 0 < u) (huA : u < A) (hua : u < aMax) (hq : 0 < q)
    (hfin : ∀ a < A, 0 ≤ corRate P μ k z a ∧ corRate P μ k z a < ⊤)
    (hcont : ContinuousOn (fun a => (corRate P μ k z a).toReal) (Iio A))
    (hzero : corRate P μ k z 0 = 0) (hqu : q ≤ (corRate P μ k z u).toReal) :
    ∃ a ∈ Ioo 0 aMax, a ≤ u ∧ corRate P μ k z a = (q : EReal) := by
  have hsub : Icc (0 : ℝ) u ⊆ Iio A := fun _ hx => hx.2.trans_lt huA
  have hmem : q ∈ Icc (corRate P μ k z 0).toReal (corRate P μ k z u).toReal := by
    rw [hzero, EReal.toReal_zero]
    exact ⟨hq.le, hqu⟩
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hu.le (hcont.mono hsub) hmem
  change (corRate P μ k z a).toReal = q at heq
  have hapos : 0 < a := ha.1.lt_of_ne' (by
    rintro rfl
    rw [hzero, EReal.toReal_zero] at heq
    exact hq.ne' heq.symm)
  obtain ⟨han, hat⟩ := hfin a (hsub ha)
  refine ⟨a, ⟨hapos, ha.2.trans_lt hua⟩, ha.2, ?_⟩
  rw [← heq, EReal.coe_toReal hat.ne ((EReal.bot_lt_coe 0).trans_le han).ne']

private theorem cor_main_rate_window {A M d₀ aMax c : ℝ}
    (hA : 0 < A) (hM : 1 ≤ M) (hd₀ : 0 < d₀) (haMax : 0 < aMax) (hc : 0 < c) :
    ∃ b₀ > 0, ∀ b, 0 < b → b ≤ b₀ →
      let d := b / (100 * M)
      let u := min (aMax / 2) (Real.exp (-(d ^ (-A))))
      0 < d ∧ d < d₀ ∧ 0 < u ∧ u < aMax ∧
        Real.exp (-(b ^ (-(A + 1)))) ≤ c * u ^ 2 := by
  let K := (100 * M) ^ A
  let B := 2 * K + |Real.log c|
  have hM' : 0 < 100 * M := by linarith
  have hK : 0 < K := Real.rpow_pos_of_pos hM' _
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (Real.log c)]
  let Q := max 1 (-Real.log (c * (aMax / 2) ^ 2))
  have hQ : 1 ≤ Q := le_max_left _ _
  let b₀ := min 1 (min (d₀ * (100 * M) / 2) (min B⁻¹ Q⁻¹))
  have hb₀ : 0 < b₀ := by
    dsimp [b₀]
    have : 0 < Q := zero_lt_one.trans_le hQ
    positivity
  refine ⟨b₀, hb₀, fun b hb hbb => ?_⟩
  dsimp only
  have hb1 : b ≤ 1 := hbb.trans (min_le_left _ _)
  have hbd : b ≤ d₀ * (100 * M) / 2 :=
    hbb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbB : b ≤ B⁻¹ :=
    hbb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbQ : b ≤ Q⁻¹ :=
    hbb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBi : B ≤ b⁻¹ := (le_inv_comm₀ hB hb).mpr hbB
  have hQi : Q ≤ b⁻¹ := (le_inv_comm₀ (zero_lt_one.trans_le hQ) hb).mpr hbQ
  have hbA : 1 ≤ b ^ (-A) := by
    calc
      1 = b ^ (0 : ℝ) := (Real.rpow_zero b).symm
      _ ≤ b ^ (-A) := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have hfactor : b ^ (-(A + 1)) = b ^ (-A) * b⁻¹ := by
    rw [neg_add, Real.rpow_add hb, Real.rpow_neg_one]
  have hdA : (b / (100 * M)) ^ (-A) = b ^ (-A) * K := by
    rw [div_eq_mul_inv, Real.mul_rpow hb.le (inv_nonneg.mpr hM'.le), Real.inv_rpow hM'.le,
      Real.rpow_neg hM'.le, inv_inv]
  refine ⟨div_pos hb hM', (div_lt_iff₀ hM').mpr (lt_of_le_of_lt hbd (by
    have := mul_pos hd₀ hM'
    linarith)), ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (Real.exp_pos _)
  · exact (min_le_left _ _).trans_lt (by linarith)
  · rw [min_def]
    split
    · have hpos : 0 < c * (aMax / 2) ^ 2 := by positivity
      apply (Real.le_log_iff_exp_le hpos).mp
      rw [hfactor]
      have h := mul_le_mul_of_nonneg_right hbA (inv_nonneg.mpr hb.le)
      linarith [le_max_right 1 (-Real.log (c * (aMax / 2) ^ 2))]
    · rw [← Real.exp_natCast_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, hfactor, hdA]
      have h := mul_le_mul_of_nonneg_left hBi (zero_le_one.trans hbA)
      have hlog := mul_le_mul_of_nonneg_right hbA (abs_nonneg (Real.log c))
      dsimp only [B] at h
      nlinarith only [h, hlog, neg_abs_le (Real.log c)]

theorem cor_main_exists_rate_witness (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (aMax M : ℝ) (haMax : 0 < aMax) (hM : 1 ≤ M) :
    ∃ p b₀ : ℝ, 1 < p ∧ 0 < b₀ ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ (b h : ℝ) (ℓ : ℕ), 0 < b → b ≤ b₀ → b ≤ 1 →
        0 < h → Real.exp (b ^ (-p)) * h ≤ ℓ →
        ∀ z : {z : Vertex 1 // z ≠ 0},
          ∃ a ∈ Ioo 0 aMax,
            corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
            ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
              corRate P μ k z t ≤ corRate P μ k z s +
                ((b / (100 * M) * (t - s) : ℝ) : EReal) := by
  obtain ⟨A, d₀, hA, hd₀, hsec⟩ := corRate_small_secants F hexp hatom P hP μ hμ
  obtain ⟨A', c, hA', hc, hrate⟩ := corRate_properties F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP μ
    hμ
  obtain ⟨b₀, hb₀, hwindow⟩ := cor_main_rate_window hA hM hd₀ (lt_min haMax hA') hc
  refine ⟨A + 1, b₀, by linarith, hb₀, fun k hk b h ℓ hb hbb hb1 hh hℓ z => ?_⟩
  let d := b / (100 * M)
  let u := min (min aMax A' / 2) (Real.exp (-(d ^ (-A))))
  obtain ⟨hd, hdd, hu, huMax, hw⟩ := hwindow b hb hbb
  change 0 < d at hd
  change d < d₀ at hdd
  change 0 < u at hu
  change u < min aMax A' at huMax
  change Real.exp (-(b ^ (-(A + 1)))) ≤ c * u ^ 2 at hw
  obtain ⟨hfin, _, _, hcont, hzero, hquad⟩ := hrate k hk z
  have huquad : u ∈ Icc 0 (A' / 2) :=
    ⟨hu.le, (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))⟩
  have hℓpos : 0 < (ℓ : ℝ) := (mul_pos (Real.exp_pos _) hh).trans_le hℓ
  have hq : b * h / ℓ ≤ Real.exp (-(b ^ (-(A + 1)))) := by
    rw [Real.exp_neg, div_le_iff₀ hℓpos, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    calc
      b * h * Real.exp (b ^ (-(A + 1))) ≤ h * Real.exp (b ^ (-(A + 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh.le hb1) (Real.exp_nonneg _)
      _ ≤ ℓ := by rwa [mul_comm]
  obtain ⟨a, ha, hau, haq⟩ := cor_main_exists_rate_of_endpoint P μ k z hu
    (huMax.trans_le (min_le_right _ _)) (huMax.trans_le (min_le_left _ _))
    (div_pos (mul_pos hb hh) hℓpos) (fun a ha => ⟨(hfin a ha).1, (hfin a ha).2.1⟩)
    hcont (hzero 0 le_rfl) (hq.trans (hw.trans (hquad u huquad)))
  refine ⟨a, ha, haq, fun s t hs hst ht => ?_⟩
  exact (hsec d ⟨hd, hdd⟩ k hk z s t hs hst
    (ht.trans (hau.trans (min_le_right _ _)))).2.2.2

end FPPLattice
