/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierNearUnitCalibration
public import LeanPool.BeurlingHelson.FourierRobustInduction
public import LeanPool.BeurlingHelson.FourierNativeGlobal

/-! # Robust comparison and bounds for near-unimodular transforms -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierNearUnitMain
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierHitCover
    FourierNearUnitCalibration
open FourierRobustGrouped FourierRobustInduction FourierDiagonalInduction FourierGlobalDefect
    FourierComplexPolar
open FourierNativeGlobal FourierSmoothGate FourierSmoothSelfCharge
open scoped ENNReal

/-- Explicit absolute tolerance for the actual robust theorem. -/
def tolerance (M : ℝ) : ℝ := Real.exp (-(3*10^12:ℝ)*M^2*Real.log (2*M))

theorem tolerance_pos (M : ℝ) : 0<tolerance M := Real.exp_pos _

theorem tolerance_small (M : ℝ) (hM : 1 ≤ M) : tolerance M≤1/1000 := by
  have hlog2 : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlog : (1:ℝ)/2≤Real.log (2*M) := hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsq : 1≤M^2 := by nlinarith
  have hprod : (1:ℝ)/2≤M^2*Real.log (2*M) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hlog)]
  have hh : 1000≤Real.exp ((3*10^12:ℝ)*M^2*Real.log (2*M)) := by
    linarith [Real.add_one_le_exp ((3*10^12:ℝ)*M^2*Real.log (2*M))]
  unfold tolerance
  rw [show -(3*10^12:ℝ)*M^2*Real.log (2*M)=-((3*10^12:ℝ)*M^2*Real.log (2*M)) by ring,Real.exp_neg]
  simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1000)).mpr hh

theorem actual_robust_comparison (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (M : ℝ) (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hne : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ tolerance M) :
    RobustComparison ν θ M := by
  intro U w z r s x hUm hwm hzm hU hw hz hU0 hw0 hz0 hUE hwE hzE hr hr1 hs hs1
  have H := robust_pair_test_two ν θ x M (tolerance M) r s U w z
    hM (tolerance_pos _).le le_rfl hr hs hν hθm hθ hne hUm hwm hzm hU hw hz hU0 hw0 hz0 hUE hwE hzE
  simpa only [min_eq_left hr1,min_eq_left hs1] using H

/-- Native complex measure version of the near-unit theorem. All analytic
comparison hypotheses discharged by the explicit binomial calibration. -/
theorem native_nearunit_global_m8 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (hne : ∀ x, |‖complexMaskedFourier z (fun _ => 1) x‖ - 1| ≤ tolerance M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x /
      (‖complexMaskedFourier z (fun _ => 1) x‖ : ℂ)) :
    BddAbove (Set.range (phaseDefect p)) ∧
    Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let : IsFiniteMeasure z.variation := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  have hν : z.variation.real Set.univ≤M := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal (show 0≤M by linarith)] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hMass
  let θ:=complexPolar z
  have hθm : Measurable θ:=complexPolar_measurable z
  have hθ (x:ℝ) : ‖θ x‖≤1:=(complexPolar_norm z x).le
  have he (x:ℝ) : complexMaskedFourier z (fun _=>1) x=maskedFourier z.variation θ (fun _=>1) x :=
    native_masked_fourier z (fun _=>1) x measurable_const 1 (by intro;simp)
  have hnear (x:ℝ) : |‖maskedFourier z.variation θ (fun _=>1) x‖-1|≤tolerance M := by
      rw [←he];exact hne x
  have cmp:=actual_robust_comparison z.variation θ M hM hν hθm hθ hnear
  apply robust_positive_measure_global z.variation M hM hMass θ hθm hθ (tolerance M)
    (tolerance_pos M).le (tolerance_small M hM) hnear cmp p hp
  intro x
  rw [←he]
  exact hphase x

theorem native_nearunit_lift_m8 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (hne : ∀ x, |‖complexMaskedFourier z (fun _ => 1) x‖ - 1| ≤ tolerance M) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧
      (∀ x,phaseExp (p x)=complexMaskedFourier z (fun _=>1) x /
        (‖complexMaskedFourier z (fun _=>1) x‖:ℂ)) ∧
      BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let : IsFiniteMeasure z.variation := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  let f := complexMaskedFourier z (fun _=>1)
  have he : f=maskedFourier z.variation (complexPolar z) (fun _=>1) := funext
    (fun x=>native_masked_fourier z (fun _=>1) x measurable_const 1 (by intro;simp))
  have hf : UniformContinuous f := by
    rw [he]
    exact maskedFourier_uniformContinuous z.variation (complexPolar z) (fun _=>1)
        (complexPolar_measurable z)
      measurable_const (fun _=>(complexPolar_norm z _).le) (by intro;simp)
  have hb (x:ℝ) : (1:ℝ)/2≤‖f x‖ := by
    have H:=abs_le.mp (hne x)
    have ht:=tolerance_small M hM
    change (1:ℝ)/2≤‖complexMaskedFourier z (fun _=>1) x‖
    linarith
  obtain ⟨p,hp,hphase⟩:=normalized_uniform_lift_exists f hf (1/2) (by norm_num) hb
  exact ⟨p,hp,hphase,native_nearunit_global_m8 z M hM hMass hne p hp.continuous hphase⟩
end FourierNearUnitMain

end
end FourierBank
