/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalInduction
public import LeanPool.BeurlingHelson.FourierCircleCoefficients
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Exact every-power theorem on the circle -/

@[expose] public section
namespace FourierBank
open scoped Real
noncomputable section
namespace FourierExactMain
open MeasureTheory FourierMeasureTransfer FourierHitCover FourierDiagonalInduction
    FourierCircleCoefficients
local notation "T" => (2*Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

theorem uniform_circle_projection :
    UniformContinuous (fun x : ℝ => (x : AddCircle T)) := by
  apply Metric.uniformContinuous_iff.2
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro x y h
  rw [dist_eq_norm,←AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (m:=x-y)).trans_lt (by simpa [dist_eq_norm] using h)

theorem circle_lift (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧ ∀ x,phaseExp (p x)=f (x:AddCircle T) := by
  let g : ℝ→ℂ := fun x=>f (x:AddCircle T)
  have hg : UniformContinuous g :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp uniform_circle_projection
  have hn (x : ℝ) : g x≠0 := by
      intro h
      have H := hunit (x:AddCircle T)
      change ‖g x‖=1 at H
      simp [h] at H
  obtain ⟨p,hp,he⟩:=continuous_argument_real g hg.continuous hn
  have he' (x : ℝ) : phaseExp (p x)=g x := by
    have hu : ‖g x‖=1 := hunit _
    simpa [phaseExp,hu] using he x
  exact ⟨p,uniform_continuous_phase_lift p hp (by simpa only [he'] using hg),he'⟩

/-- Wiener norm as an extended nonnegative real, so a non-summable
Fourier series has norm infinity rather than the default real tsum zero. -/
def wienerNorm (f : C(AddCircle T, ℂ)) : ENNReal := by
  classical
  exact if Summable (fun k=>‖AddCircle.fourierCoeff f k‖) then
    ENNReal.ofReal (∑' k,‖AddCircle.fourierCoeff f k‖) else ⊤

/-- The unconditional individual-power theorem with literal Haar Fourier
coefficients, arbitrary continuous unit-modulus circle function, and explicit
unknown phase defect d fixed once for all powers. Nonaffinity excludes a scalar
character without a supplied lift or a regularity assumption. -/
theorem exact_circle_every_power (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ a b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp (a*x+b)) :
    ∃ d>0,∀ n : ℕ,Real.exp 1≤Real.log (2+(n:ℝ)*d) →
      ENNReal.ofReal (Real.log (2+(n:ℝ)*d)/
        (4*realLineConstant*(Real.log (Real.log (2+(n:ℝ)*d)))^2)) ≤ wienerNorm (f^n)^8 := by
  classical
  obtain ⟨p,hp,hlift⟩:=circle_lift f hunit
  have hn : ¬∃ a b : ℝ,∀ x,p x=a*x+b := by
    rintro ⟨a,b,h⟩
    exact hna ⟨a,b,fun x=>by rw [←hlift,h x]⟩
  have hr : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ→ℂ) (M : ℝ)
      (p : ℝ→ℝ), 1≤M → ν Set.univ≤ENNReal.ofReal M →
      Measurable θ → (∀ x, ‖θ x‖≤1) → UniformContinuous p →
      (∀ x, phaseExp (p x)=maskedFourier ν θ (fun _=>1) x) →
      (∀ t, Real.log (2+phaseDefect p t)≤realLineConstant*M^8*(Real.log (2*M))^2) :=
    fun ν _ θ M p hM hMass hθm hθ hp hphase => real_line_m8 ν M p hM hMass θ hθm hθ hp hphase
  obtain ⟨d,hd,h⟩:=circle_every_power_conditional realLineConstant realLineConstant_ge_one hr f p
      hp hlift hn
  refine ⟨d,hd,?_⟩
  intro n hl
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff (f^n) k‖)
  · simp only [wienerNorm,hs,ite_true]
    rw [←ENNReal.ofReal_pow (tsum_nonneg (fun _=>norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (h n hs hl)
  · simp only [wienerNorm,hs,ite_false]
    simp

end FourierExactMain

end
end FourierBank
