/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusM8
public import LeanPool.BeurlingHelson.FourierNearUnitMain

/-! # Near-unimodular series and torus oscillation -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTorusNearUnit
open MeasureTheory UnitAddTorus FourierHitCover FourierGlobalDefect FourierDiagonalInduction
open FourierMeasureTransfer FourierMeasureGates FourierTorusLine FourierTorusM8 FourierNearUnitMain
    FourierRobustInduction
open scoped BigOperators ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Countable ι] [Nonempty ι]

theorem real_frequency_nearunit (c : ι → ℂ) (f : ι → ℝ) (hf : Function.Injective f)
    (hs : Summable (fun k => ‖c k‖)) (M : ℝ) (hM : 1 ≤ M)
    (hMass : (∑' k, ‖c k‖) ≤ M)
    (hne : ∀ t, |‖∑' k, c k * χ t (f k)‖ - 1| ≤ tolerance M) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧
      (∀ x,phaseExp (p x)=(∑' k,c k*χ x (f k))/(‖∑' k,c k*χ x (f k)‖:ℂ)) ∧
      BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let ν := realSpectralMeasure c f
  let : IsFiniteMeasure ν := realSpectralMeasure_finite c f hs
  let θ := realSpectralPhase c f
  have hν : ν Set.univ≤ENNReal.ofReal M :=
      (realSpectralMeasure_mass c f hs).le.trans (ENNReal.ofReal_le_ofReal hMass)
  have hν' : ν.real Set.univ≤M := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal (show 0≤M by linarith)] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hν
  have hθm : Measurable θ := realSpectralPhase_measurable c f
  have hθ : ∀ x,‖θ x‖≤1 := realSpectralPhase_norm c f
  let g : ℝ→ℂ := fun x=>maskedFourier ν θ (fun _=>1) x
  have he (x : ℝ) : g x=∑' k,c k*χ x (f k) := realSpectralMeasure_transform c f hf x
  have hn (x : ℝ) : |‖g x‖-1|≤tolerance M := by rw [he];exact hne x
  have hgu : UniformContinuous g := maskedFourier_uniformContinuous ν θ (fun _=>1) hθm
      measurable_const hθ (by intro;simp)
  have hb (x:ℝ) : (1:ℝ)/2≤‖g x‖ := by
    have H := abs_le.mp (hn x)
    have ht := tolerance_small M hM
    linarith
  obtain ⟨p,hp,hphase⟩:=normalized_uniform_lift_exists g hgu (1/2) (by norm_num) hb
  have cmp := actual_robust_comparison ν θ M hM hν' hθm hθ hn
  have H := robust_positive_measure_global ν M hM hν θ hθm hθ (tolerance M) (tolerance_pos M).le
    (tolerance_small M hM) hn cmp p hp.continuous hphase
  refine ⟨p,hp,?_,H⟩
  intro x
  rw [hphase,he]

/-- Literal actual near-unit finite torus theorem, on an independent dense
one-parameter line, for the actual multivariate Haar coefficients. -/
theorem torus_nearunit_global (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hs : Summable (fun k => ‖mFourierCoeff f k‖))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' k, ‖mFourierCoeff f k‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧
      (∀ x,phaseExp (p x)=f (line (finiteDirection r) x)/(‖f (line (finiteDirection r) x)‖:ℂ)) ∧
      BddAbove (Set.range (phaseDefect p)) ∧
      Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let v := finiteDirection r
  let c : (Fin r→ℤ)→ℂ := mFourierCoeff f
  let F : (Fin r→ℤ)→ℝ := fun k=>2*Real.pi*frequency v k
  have hf : Function.Injective F := by
    intro k l he
    apply independent_frequency_injective v (finiteDirection_independent r)
    exact mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) he
  have he (x : ℝ) : f (line v x)=∑' k,c k*χ x (F k) :=
    torus_series_identity f v hs x
  have hn (x : ℝ) : |‖∑' k,c k*χ x (F k)‖-1|≤tolerance M := by rw [←he];exact hne _
  obtain ⟨p,hp,hphase,H⟩:=real_frequency_nearunit c F hf hs M hM hMass hn
  refine ⟨p,hp,?_,H⟩
  intro x
  rw [hphase,←he]

variable {d : Type*} [Fintype d]

/- Extend the four-point translation difference from an actual dense
one-parameter line to all torus points. -/
omit [Fintype d] in
theorem dense_line_pair_bound (P : C(UnitAddTorus d, ℝ)) (v : d → ℝ)
    (hd : DenseRange (line v)) (D : ℝ)
    (h : ∀ t x y, |P (line v (x + t)) - P (line v x) - (P (line v (y + t)) - P (line v y))| ≤ D) :
    ∀ t x y : UnitAddTorus d, |P (x+t)-P x-(P (y+t)-P y)|≤D := by
  have aux (F : UnitAddTorus d→ℝ) (hF : Continuous F)
      (hh : ∀ t,F (line v t)≤D) : ∀ x,F x≤D := by
    have hc : IsClosed {x : UnitAddTorus d | F x≤D} := isClosed_le hF continuous_const
    have hs : Set.range (line v)⊆{x : UnitAddTorus d | F x≤D} := by
      rintro _ ⟨t,rfl⟩
      exact hh t
    have H := closure_minimal hs hc
    rw [hd.closure_range] at H
    exact fun x=>H (Set.mem_univ x)
  have h1 (t y : ℝ) (x : UnitAddTorus d) :
      |P (x+line v t)-P x-(P (line v y+line v t)-P (line v y))|≤D := by
    apply aux _ (by fun_prop) _ x
    intro s
    simpa only [line_add] using h t s y
  have h2 (t : ℝ) (x y : UnitAddTorus d) :
      |P (x+line v t)-P x-(P (y+line v t)-P y)|≤D := by
    apply aux _ (by fun_prop) _ y
    intro s
    exact h1 t s x
  intro t x y
  apply aux _ (by fun_prop) _ t
  intro s
  exact h2 s x y

/- A full four-point bound controls the entire real phase oscillation:
use a point of maximum P as a nonpositive-increment comparison. -/
omit [Fintype d] in
theorem torus_oscillation_of_pair_bound (P : C(UnitAddTorus d, ℝ)) (D : ℝ)
    (h : ∀ t x y : UnitAddTorus d, |P (x+t)-P x-(P (y+t)-P y)|≤D) :
    ∀ x y,|P x-P y|≤D := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty P.continuous.continuousOn
  have hzmax (w : UnitAddTorus d) : P w≤P z := hz (Set.mem_univ w)
  have hle (x y : UnitAddTorus d) : P x-P y≤D := by
    have hh := (abs_le.mp (h (x-y) y z)).2
    rw [show y+(x-y)=x by abel] at hh
    linarith [hzmax (z+(x-y))]
  intro x y
  exact abs_le.mpr ⟨by linarith [hle y x],hle x y⟩

/-- If the normalized phase comes with a real torus lift after subtraction
of an integer character, the rigorous real-line global bound controls the
oscillation of that very phase. No decomposition theorem is assumed. -/
theorem torus_nearunit_phase_oscillation (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hs : Summable (fun k => ‖mFourierCoeff f k‖)) (M : ℝ) (hM : 1 ≤ M)
    (hMass : (∑' k, ‖mFourierCoeff f k‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M)
    (P : C(UnitAddTorus (Fin r), ℝ)) (k : Fin r → ℤ)
    (hPhase : ∀ x, f x / (‖f x‖ : ℂ) = phaseExp (P x) * mFourier k x) :
    ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let v := finiteDirection r
  obtain ⟨p,hp,harg,hB,hD⟩:=torus_nearunit_global r f hs M hM hMass hne
  let q : ℝ→ℝ := fun t=>P (line v t)+2*Real.pi*t*frequency v k
  have hq : Continuous q := by
    unfold q
    apply (P.continuous.comp (line_continuous v)).add
    fun_prop
  have hphase (t : ℝ) : phaseExp (p t)=phaseExp (q t) := by
    rw [harg,hPhase,line_fourier]
    unfold q phaseExp
    push_cast
    rw [add_mul,Complex.exp_add]
  have hdiff := lift_difference_constant p q hp.continuous hq hphase
  have hpair (t x y : ℝ) : |P (line v (x+t))-P
      (line v x)-(P (line v (y+t))-P (line v y))|≤globalDefect p := by
    have hh := (defect_pair_le p hp t x y).trans (defect_le_global p hB t)
    have he : P (line v (x+t))-P (line v x)-(P (line v (y+t))-P (line v y))=
        incr p t x-incr p t y := by
      have h1:=hdiff (x+t)
      have h2:=hdiff x
      have h3:=hdiff (y+t)
      have h4:=hdiff y
      unfold q at h1 h2 h3 h4
      unfold incr
      linarith
    rw [he]
    exact hh
  have hpair' := dense_line_pair_bound P v (finiteDirection_dense r) (globalDefect p) hpair
  have hosc := torus_oscillation_of_pair_bound P (globalDefect p) hpair'
  intro x y
  exact (Real.log_le_log (by positivity) (by linarith [hosc x y])).trans hD

end FourierTorusNearUnit

end
end FourierBank
