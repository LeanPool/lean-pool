/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.IsOs
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Closing.Main
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SmallMean.SlabPairs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.OsTools

/-! # The point-to-point strip competitor for Lemma `flat` -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Record FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_log_sq_le (n : ℝ) (hn : 1 ≤ n) :
    Real.log (2 + n) ^ 2 ≤ (Real.log 3 + 200) ^ 2 * n ^ rhoExp := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let r : ℝ := 1 / 200
  have hr : 0 < r := by norm_num [r]
  have hnr : 1 ≤ n ^ r := Real.one_le_rpow hn hr.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn₀ r)
  rw [Real.log_rpow hn₀] at hlog
  have hlogn : Real.log n ≤ 200 * n ^ r := by
    dsimp [r] at hlog
    linarith only [hlog]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogsum : Real.log (2 + n) ≤ (Real.log 3 + 200) * n ^ r := by
    have h := Real.log_le_log (by positivity : 0 < 2 + n) (show 2 + n ≤ 3 * n by linarith)
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hn₀.ne'] at h
    linarith only [h, hlogn, mul_le_mul_of_nonneg_left hnr hlog3,
      add_mul (Real.log 3) 200 (n ^ r)]
  calc
    _ ≤ ((Real.log 3 + 200) * n ^ r) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogsum 2
    _ = _ := by
      rw [mul_pow, pow_two (n ^ r), ← Real.rpow_add hn₀]
      congr 2
      norm_num [r, rhoExp]

/-- The horizontal strip competitor has an exponential upper moment at the record scale. -/
theorem flat_isOs_strip_competitor (M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hM : X.IsUpperBound M) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℝ, 3 ≤ n → IsRecord X n →
      Cited.IsOs X.P 1 (K * envelope X n) (fun ω => stripDist M (X.ρ ω) n 0 (n • e₁) - n) := by
  obtain ⟨C, hC, hslab, _⟩ := Closing.slabStatement_holds 1 le_rfl X hnorm M hM
  let D := (Real.log 3 + 200) ^ 2
  refine ⟨C * D + 1, by dsimp [D]; positivity, fun n hn hrec => ?_⟩
  let sl : Slab 1 := e1Slab 0 n
  have hn₀ : 0 < n := by linarith
  have hw : sl.width = n := rfl
  have hpair : Contracts.IsSlabPair sl 0 0 (n • e₁) := by
    refine ⟨Or.inl ⟨⟨0, rfl, by simp [sl, e1Slab]⟩, ⟨n • e₁, ?_, by simp [sl, e1Slab]⟩⟩,
      by simp [hw, hn₀.le], ?_⟩
    · change Pt.lon (n • (e₁ : Pt 1)) = sl.width
      simp [hw]
    · rw [sub_zero, norm_smul, norm_e₁, Real.norm_eq_abs, abs_of_pos hn₀, mul_one, hw]
      exact le_mul_of_one_le_left hn₀.le (Real.le_sqrt_of_sq_le (by norm_num))
  have hos := (hslab sl 0 (show 2 < sl.width by rw [hw]; linarith)).2
  let T (ω : X.Ω) := X.TRV n ω - n
  let S (ω : X.Ω) := X.slabTime M sl ω 0 (n • e₁) - X.passTime ω 0 (n • e₁)
  have hS : AEMeasurable S X.P :=
    (Infra.Slab.aemeasurable_slabTime X hM sl 0 (n • e₁)).sub (Profiles.aemeasurable_passTime _ _)
  have hlog : 0 < Real.log (2 + n) := Real.log_pos (by linarith)
  have hθ : 0 < C * Real.log (2 + n) ^ 2 := by positivity
  rw [hw] at hos
  have hs : Cited.IsOs X.P 1 (C * Real.log (2 + n) ^ 2) S :=
    hos.mono zero_le_one hθ hS (ae_of_all _ fun ω =>
      SmallMean.sub_le_iSup_slabPair X hM (hw ▸ hn₀.le) 0 ω hpair)
  have hQ : 0 < envelope X n := (Real.rpow_pos_of_pos hn₀ _).trans_le (trialScale_envelope X
    hrec.1).2.1
  have ht : Cited.IsOs X.P 1 (envelope X n) T := by
    refine ⟨(Profiles.aemeasurable_passTime _ _).sub_const n, ?_⟩
    have he := lintegral_exp_le_two_qScale X (hrec.2 ▸ hQ : 0 < qScale X n)
    rw [hrec.2] at he
    simp only [Real.rpow_one]
    exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hQ.le))).trans he
  have hscale : C * Real.log (2 + n) ^ 2 + envelope X n ≤ (C * D + 1) * envelope X n := by
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((flat_log_sq_le n hrec.1).trans (mul_le_mul_of_nonneg_left (trialScale_envelope X hrec.1).2.1
        (sq_nonneg _))) hC.le) _
  have hadd := (Profiles.isOs_add hs ht hθ hQ).mono_scale zero_le_one (add_pos hθ hQ) hscale
  refine hadd.congr (ae_of_all _ fun ω => ?_)
  change S ω + T ω = _
  dsimp [S, T, Setting.TRV]
  change X.slabTime M sl ω 0 (n • e₁) - X.passTime ω 0 (n • e₁) +
    (X.passTime ω 0 (n • e₁) - n) = X.slabTime M sl ω 0 (n • e₁) - n
  ring

end FPPFluctuations.Flat
