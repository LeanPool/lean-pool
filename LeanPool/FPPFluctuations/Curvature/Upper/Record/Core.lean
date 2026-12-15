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
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Lattice.ScTail.Record
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Regular records and the reduction to the core estimate

The record trial gives the passage-time profile in pl:912. The core estimate
excludes failures at half of any sufficiently large regular record (pl:844–861).
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- Records give the profile of the pair estimate with `D = 1` (pl:912). -/
theorem upperTailProfile_of_upperRecordTail (P : Measure (Config 1)) (μ : PtNorm 1) {ρ : ℝ}
    (hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) {n : ℕ} {A x : ℝ} (hA : 1 ≤ A) (hx : 1 ≤ x)
    (hrec : UpperRecordTail P μ ρ n A) :
    UpperTailProfile P μ ρ 1 x (fun s => A * x * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) := by
  intro s hs y hy v hv
  let m := max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  let t := (y : ℝ) / s
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  have hA₀ := zero_lt_one.trans_le hA
  have hx₀ := zero_lt_one.trans_le hx
  have hv₀ := zero_lt_one.trans_le hv
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hnonneg : 0 ≤ envelopeB μ ρ (A * x * m) s t :=
    ((scaleRA_spec μ (mul_pos (mul_pos hA₀ hx₀) hm) (zero_lt_one.trans_le hs') t).1.trans_le
      (scaleRA_le_envelopeB μ hρ (mul_pos (mul_pos hA₀ hx₀) hm) hs' t)).le
  have hB : envelopeB μ ρ (A * m * v) s t ≤
      max (v / x) ((v / x) ^ 2) * envelopeB μ ρ (A * x * m) s t := by
    by_cases h : 1 ≤ v / x
    · have hscale := (envelopeB_amplitude μ hρ (mul_pos (mul_pos hA₀ hx₀) hm) hs' h t).2
      have heq : v / x * (A * x * m) = A * m * v := by field_simp
      rw [heq] at hscale
      exact hscale.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)
    · have h' : 1 ≤ x / v := (le_div_iff₀ hv₀).mpr (by
        simpa only [one_mul] using (div_le_one hx₀).mp (le_of_not_ge h))
      have hscale := (envelopeB_amplitude μ hρ (mul_pos (mul_pos hA₀ hm) hv₀) hs' h' t).1
      have heq : x / v * (A * m * v) = A * x * m := by field_simp
      rw [heq] at hscale
      have hinv : (x / v)⁻¹ = v / x := inv_div _ _
      calc
        _ ≤ (x / v)⁻¹ * envelopeB μ ρ (A * x * m) s t :=
          (le_inv_mul_iff₀ (div_pos hx₀ hv₀)).mpr hscale
        _ ≤ _ := by
          rw [hinv]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
  simp only [one_mul]
  exact (measure_mono fun _ hω => hB.trans_lt hω).trans (hrec s hs y hy v hv)

private theorem upper_record_ratio_tendsto_zero (a : ℕ → ℝ) {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (ha : ∀ s : ℕ, 1 ≤ s → 0 ≤ a s)
    (hbound : ∀ s : ℕ, 1 ≤ s →
      a s ≤ C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s))) :
    Tendsto (fun s : ℕ => a s / (s : ℝ) ^ ((1 - ρ) / 4)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℕ => (2 * C) * (Real.log s / (s : ℝ) ^ (ρ / 4))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show 0 < ρ / 4 by positivity)).tendsto_div_nhds_zero
    simpa only [Function.comp_apply, mul_zero] using
      (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * C)
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with s hs
    exact div_nonneg (ha s hs) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    have hs' : 2 ≤ (s : ℝ) := by exact_mod_cast hs
    have hs₀ : 0 < (s : ℝ) := by linarith
    have hlog : Real.sqrt (Real.log (2 + s)) ≤ 2 * Real.log s := by
      have hlog₀ : 1 ≤ Real.log (2 + s) := by
        have hratio : 1 ≤ 2 * (1 + (s : ℝ)) / (1 + (s : ℝ) + 2) :=
          (le_div_iff₀ (by linarith)).2 (by linarith)
        simpa only [show 1 + (1 + (s : ℝ)) = 2 + s by ring] using
          hratio.trans (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 + (s : ℝ) by linarith))
      have hlogSq : Real.log (2 + s) ≤ Real.log (2 + s) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (zero_le_one.trans hlog₀) hlog₀
      calc
        _ ≤ Real.log (2 + s) := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hlog₀, hlogSq⟩
        _ ≤ Real.log ((s : ℝ) ^ 2) := Real.log_le_log (by linarith)
          (by nlinarith only [hs', sq_nonneg ((s : ℝ) - 2)])
        _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]
    have hpow : (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) / (s : ℝ) ^ ((1 - ρ) / 4) =
        1 / (s : ℝ) ^ (ρ / 4) := by
      have he : (1 : ℝ) / 4 - ρ / 2 - (1 - ρ) / 4 = -(ρ / 4) := by ring
      rw [← Real.rpow_sub hs₀, he, Real.rpow_neg hs₀.le, one_div]
    calc
      _ ≤ C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * (2 * Real.log s) /
          (s : ℝ) ^ ((1 - ρ) / 4) := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs₀.le _)
        exact (hbound s (by omega)).trans
          (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC (Real.rpow_nonneg hs₀.le _)))
      _ = (2 * C * Real.log s) *
          ((s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) / (s : ℝ) ^ ((1 - ρ) / 4)) := by ring
      _ = _ := by rw [hpow]; ring

/-- The core reduction (pl:844–861): the bound for records at `B_{Ax}/4` gives u:upper on `|t| ≤ 1`
(port of `measure_abs_passageTime_sub_gt_le_envelopeB_of_scCore`, range `|y| ≤ n`). -/
theorem measure_abs_passageTime_sub_gt_le_envelopeB_of_upperCore (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (hcore : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → UpperRecordTail P μ ρ n A →
      ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨C, hC, hspec⟩ := upperTailParam_spec F hF P hP μ hμ ρ hρ hρ'
  let a := upperTailParam P μ ρ
  have hpos (s : ℕ) (hs : 1 ≤ s) : 0 < a s := zero_lt_one.trans_le (hspec s hs).1
  have hbounded : ∃ K : ℝ, ∀ s : ℕ, 1 ≤ s → a s ≤ K := by
    by_contra h
    have hunb (K : ℝ) : ∃ s : ℕ, 1 ≤ s ∧ K ≤ a s := by
      by_contra hn
      exact h ⟨K, fun s hs => le_of_lt (lt_of_not_ge fun hk => hn ⟨s, hs, hk⟩)⟩
    have hdecay := upper_record_ratio_tendsto_zero a hρ hC.le
      (fun s hs => (hpos s hs).le) (fun s hs => (hspec s hs).2.2)
    obtain ⟨A₀, _, hcore⟩ := hcore
    obtain ⟨n, hn, hlarge, hreg⟩ := sc_exists_record a (by linarith : 0 < (1 - ρ) / 4)
      hpos hdecay hunb (max A₀ 2)
    have hrecord : UpperRecordTail P μ ρ n (a n) := fun s hs =>
      upperTailAt_mono P μ hρ hs (hpos s hs) (hreg s hs) (hspec s hs).2.1
    have hcore' := hcore n (a n) hn ((le_max_left _ _).trans hlarge) hrecord
    have hhalf : 1 ≤ a n / 2 := by linarith only [(le_max_right A₀ (2 : ℝ)).trans hlarge]
    have hfail : ¬ UpperTailAt P μ ρ n (a n / 2) := by
      intro htrial
      have hbelow : BddBelow {b : ℝ | 1 ≤ b ∧ UpperTailAt P μ ρ n b} :=
        ⟨1, fun _ hb => hb.1⟩
      have hle : a n ≤ a n / 2 := csInf_le hbelow ⟨hhalf, htrial⟩
      linarith only [hle, hpos n hn]
    apply hfail
    intro y hy x hx
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hz : 0 < a n / 2 * x := mul_pos (zero_lt_one.trans_le hhalf) (zero_lt_one.trans_le hx)
    have hB := (envelopeB_amplitude μ hρ hz hn' (by norm_num : (1 : ℝ) ≤ 2) ((y : ℝ) / n)).2
    rw [show 2 * (a n / 2 * x) = a n * x by ring, show (2 : ℝ) ^ 2 = 4 by norm_num] at hB
    have hthreshold : envelopeB μ ρ (a n * x) n ((y : ℝ) / n) / 4 ≤
        envelopeB μ ρ (a n / 2 * x) n ((y : ℝ) / n) :=
      (div_le_iff₀ (by norm_num)).2 (hB.trans_eq (mul_comm _ _))
    exact (measure_mono fun _ hω => hthreshold.trans_lt hω).trans (hcore' y hy x hx)
  obtain ⟨K, hK⟩ := hbounded
  have hK₁ : 1 ≤ K := (hspec 1 le_rfl).1.trans (hK 1 le_rfl)
  refine ⟨K ^ 2, by positivity, fun n hn y hy x hx => ?_⟩
  have htrial := upperTailAt_mono P μ hρ hn (hpos n hn) (hK n hn) (hspec n hn).2.1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hKx : 1 ≤ K * x := one_le_mul_of_one_le_of_one_le hK₁ hx
  have hB := (envelopeB_amplitude μ hρ zero_lt_one hn' hKx ((y : ℝ) / n)).2
  rw [mul_one, mul_pow] at hB
  exact (measure_mono fun _ hω => hB.trans_lt hω).trans (htrial y hy x hx)

end FPPCurvature
