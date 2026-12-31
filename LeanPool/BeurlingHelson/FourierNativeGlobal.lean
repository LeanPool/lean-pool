/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierDiagonalInduction
public import LeanPool.BeurlingHelson.FourierComplexPolar

/-! # Global bounds for complex measures on the line -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierNativeGlobal
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierHitCover
open FourierDiagonalInduction FourierGlobalDefect FourierComplexPolar
open scoped ENNReal

theorem actual_positive_measure_global (ν : Measure ℝ) [IsFiniteMeasure ν]
    (M : ℝ) (p : ℝ → ℝ) (hM : 1 ≤ M) (hMass : ν Set.univ ≤ ENNReal.ofReal M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x) :
    BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 ∧
      extendedDefect p≤ENNReal.ofReal (Real.exp (realLineConstant*M^8*(Real.log (2*M))^2)-2) := by
  have hUCf := maskedFourier_uniformContinuous ν θ (fun _=>1) hθm measurable_const hθ
      (by intro; simp)
  have hUCphase : UniformContinuous (fun x=>phaseExp (p x)) := by
    have heq : (fun x=>phaseExp (p x))=maskedFourier ν θ (fun _=>1) := funext hphase
    rwa [heq]
  have hpUC := uniform_continuous_phase_lift p hp hUCphase
  let K := realLineConstant*M^8*(Real.log (2*M))^2
  have H := real_line_m8 ν M p hM hMass θ hθm hθ hpUC hphase
  have hpoint (t:ℝ) : phaseDefect p t≤Real.exp K-2 := by
    have hh := (Real.log_le_iff_le_exp (by linarith [defect_nonneg p hpUC t])).mp (H t)
    change 2+phaseDefect p t≤Real.exp K at hh
    linarith only [hh]
  have hb := bounded_range p (Real.exp K-2) hpoint
  have he : 0≤Real.exp K-2 := (defect_nonneg p hpUC 0).trans (hpoint 0)
  refine ⟨hb,?_,(extended_le_iff p _ he).mpr hpoint⟩
  have hsup := global_le p _ hpoint
  apply (Real.log_le_iff_le_exp (by linarith [global_nonneg p hpUC hb])).mpr
  linarith only [hsup]

/-- Literal native complex measure theorem. No externally supplied polar
factor, phase uniform continuity, or finite-defect premise. -/
theorem native_global_m8 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = complexMaskedFourier z (fun _ => 1) x) :
    BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 ∧
      extendedDefect p≤ENNReal.ofReal (Real.exp (realLineConstant*M^8*(Real.log (2*M))^2)-2) := by
  let : IsFiniteMeasure z.variation := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  exact actual_positive_measure_global z.variation M p hM hMass (complexPolar z)
    (complexPolar_measurable z) (fun _=>(complexPolar_norm z _).le) hp
    (fun x=>(hphase x).trans
        (native_masked_fourier z (fun _=>1) x measurable_const 1 (by intro; simp)))

/-- Existence form: a unitary native Fourier transform has a globally
uniformly continuous real lift and the same finite global defect bound. -/
theorem native_unitary_lift_m8 (z : ComplexMeasure ℝ) (M : ℝ)
    (hM : 1 ≤ M) (hMass : z.variation Set.univ ≤ ENNReal.ofReal M)
    (hUnit : ∀ x, ‖complexMaskedFourier z (fun _ => 1) x‖ = 1) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧ (∀ x,phaseExp (p x)=complexMaskedFourier z (fun _=>1) x) ∧
      BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let : IsFiniteMeasure z.variation := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  let f:=complexMaskedFourier z (fun _=>1)
  have he : f=maskedFourier z.variation (complexPolar z) (fun _=>1) := funext
    (fun x=>native_masked_fourier z (fun _=>1) x measurable_const 1 (by intro; simp))
  have hf : UniformContinuous f := by
    rw [he]
    exact maskedFourier_uniformContinuous z.variation (complexPolar z) (fun _=>1)
        (complexPolar_measurable z)
      measurable_const (fun _=>(complexPolar_norm z _).le) (by intro;simp)
  obtain ⟨p,hp,harg⟩:=normalized_uniform_lift_exists f hf 1 (by norm_num) (fun x=>(hUnit x).ge)
  have hphase (x:ℝ) : phaseExp (p x)=f x := by
    have h := harg x
    change phaseExp (p x)=f x/(‖f x‖:ℂ) at h
    rw [show ‖f x‖=1 from hUnit x,Complex.ofReal_one,div_one] at h
    exact h
  have H := native_global_m8 z M hM hMass p hp.continuous hphase
  exact ⟨p,hp,hphase,H.1,H.2.1⟩

end FourierNativeGlobal

end
end FourierBank
