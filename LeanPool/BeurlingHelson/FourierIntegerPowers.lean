/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierExactMain
public import LeanPool.BeurlingHelson.FourierCircleGlobal
public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierDiagonalInduction

/-! # Integer powers of circle maps -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierIntegerPowers
open scoped Real ENNReal
open MeasureTheory FourierMeasureTransfer FourierHitCover FourierGlobalDefect
open FourierDiagonalInduction FourierCircleCoefficients FourierExactMain FourierExactSeriesTransfer
    FourierM8Exponent
local notation "T" => (2*Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

/-- Literal integer power of a circle function with no zeros; not a
separately chosen function or coefficient family. -/
def intPower (f : C(AddCircle T, ℂ)) (hf : ∀ x, f x ≠ 0) (n : ℤ) : C(AddCircle T,ℂ) :=
  continuousIntPower f hf n

theorem intPower_apply (f : C(AddCircle T, ℂ)) (hf : ∀ x, f x ≠ 0) (n : ℤ) (x : AddCircle T) :
    intPower f hf n x=f x^n := rfl

theorem intPower_nat (f : C(AddCircle T, ℂ)) (hf : ∀ x, f x ≠ 0) (n : ℕ) :
    intPower f hf n=f^n := by ext x;simp [intPower, continuousIntPower]

theorem phaseExp_zsmul (p : ℝ) (n : ℤ) :
    phaseExp ((n:ℝ)*p)=(phaseExp p)^n := by
  unfold phaseExp
  push_cast
  rw [mul_assoc,Complex.exp_intCast_mul]

/-- Pointwise integer powers satisfy the actual logarithmic-power lower
bound with the global defect of the single original phase. No summability
assumption is imposed on any individual power. -/
theorem circle_global_integer_of_lift (f : C(AddCircle T, ℂ))
    (p : ℝ → ℝ) (hp : UniformContinuous p)
    (hlift : ∀ x, phaseExp (p x) = f (x : AddCircle T))
    (hB : BddAbove (Set.range (phaseDefect p)))
    (hf : ∀ x, f x ≠ 0) :
    ∀ n : ℤ, Real.exp 1≤Real.log (2+|(n:ℝ)| *globalDefect p) →
      ENNReal.ofReal (Real.log (2+|(n:ℝ)| *globalDefect p)/
        (4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *globalDefect p)))^2))≤wienerNorm
            (intPower f hf n)^8 := by
  classical
  intro n hl
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff (intPower f hf n) k‖)
  · let c : ℤ→ℂ := AddCircle.fourierCoeff (intPower f hf n)
    let μ := spectralMeasure c
    let : IsFiniteMeasure μ := spectralMeasure_finite c hs
    let M := ∑' k,‖c k‖
    let q := fun x=>(n:ℝ)*p x
    have hseries (x:ℝ) : phaseExp (q x)=∑' k,c k*χ x (k:ℝ) := by
      unfold q c
      rw [phaseExp_zsmul,hlift,←intPower_apply f hf n]
      exact circle_series_identity (intPower f hf n) hs x
    have hM : 1≤M :=
        norm_sum_ge_one c hs (by rw [←hseries 0]; unfold phaseExp; rw [Complex.norm_exp]; simp)
    have hm : μ Set.univ≤ENNReal.ofReal M := le_of_eq (spectralMeasure_mass c hs)
    have ha (x:ℝ) : phaseExp (q x)=maskedFourier μ (spectralPhase c) (fun _=>1) x := by
      rw [hseries,spectralMeasure_transform]
    have hq : UniformContinuous q := uniform_scaled p hp _
    let K := realLineConstant*M^8*(Real.log (2*M))^2
    have H := real_line_m8 μ M q hM hm (spectralPhase c) (spectralPhase_measurable c)
        (spectralPhase_norm c) hq ha
    have hpoint (t:ℝ) : phaseDefect q t≤Real.exp K-2 := by
      have Ht := (Real.log_le_iff_le_exp (by linarith [defect_nonneg q hq t])).mp (H t)
      change 2+phaseDefect q t≤Real.exp K at Ht
      linarith only [Ht]
    have hlog : Real.log (2+globalDefect q)≤K := by
      have hh := log_global_of_pointwise q hq (Real.exp K-2) hpoint
      rw [show 2+(Real.exp K-2)=Real.exp K by ring,Real.log_exp] at hh
      exact hh
    have hscale : globalDefect q=|(n:ℝ)| *globalDefect p := global_scale p hp hB _
    rw [hscale] at hlog
    have hh:=invert_m8 M realLineConstant _ hM realLineConstant_ge_one hl hlog
    simp only [wienerNorm,hs,ite_true]
    rw [←ENNReal.ofReal_pow (tsum_nonneg (fun _=>norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hh
  · simp only [wienerNorm,hs,ite_false]
    simp

theorem nonzero_of_unit (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1) :
    ∀ x,f x≠0 := nonzero_of_unimodular f hunit

/-- The nonaffine condition is literally equivalent to excluding a scalar
continuous circle character, whose slope is an integer. -/
theorem affine_circle_integer (f : C(AddCircle T, ℂ)) :
    (∃ a b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp (a*x+b)) ↔
    (∃ k : ℤ,∃ b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp ((k:ℝ)*x+b)) := by
  constructor
  · rintro ⟨a,b,h⟩
    have h0 := h 0
    have hT := h T
    rw [AddCircle.coe_period] at hT
    simp only [mul_zero,zero_add] at h0
    have he : phaseExp (a*T+b)=phaseExp b := by
      rw [←hT,←h0]
      rfl
    obtain ⟨n,hn⟩ := equal_phase_integer (a*T+b) b he
    have hm : a*T=(n:ℝ)*T := by linarith only [hn]
    have ha : a=(n:ℝ) := (mul_left_inj' (by positivity : T≠0)).mp hm
    exact ⟨n,b,fun x=>by rw [←ha,h x]⟩
  · rintro ⟨k,b,h⟩
    exact ⟨k,b,h⟩

theorem phaseExp_add (a b : ℝ) : phaseExp (a+b)=phaseExp a*phaseExp b := by
  unfold phaseExp
  push_cast
  rw [add_mul,Complex.exp_add]

theorem phaseExp_character (k : ℤ) (x : ℝ) :
    phaseExp ((k:ℝ)*x)=AddCircle.fourier k (x:AddCircle T) := by
  rw [fourier_circle_char]
  unfold χ phaseExp
  congr 1
  push_cast
  ring

/-- Integer affine lift is precisely a constant of modulus one times
the actual Haar Fourier character on the quotient circle. -/
theorem integer_affine_iff_scalar_character (f : C(AddCircle T, ℂ)) :
    (∃ k : ℤ,∃ b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp ((k:ℝ)*x+b)) ↔
    (∃ k : ℤ,∃ z:ℂ,‖z‖=1 ∧ ∀ y:AddCircle T,f y=z*AddCircle.fourier k y) := by
  constructor
  · rintro ⟨k,b,h⟩
    refine ⟨k,phaseExp b,?_,?_⟩
    · unfold phaseExp
      rw [Complex.norm_exp]
      simp
    · intro y
      obtain ⟨x,rfl⟩:=QuotientAddGroup.mk_surjective y
      rw [show f (x:AddCircle T)=phaseExp ((k:ℝ)*x+b) from h
          x,phaseExp_add,phaseExp_character,mul_comm]
  · rintro ⟨k,z,hz,h⟩
    have hzn : z≠0 := by intro e; simp [e] at hz
    obtain ⟨q,hq,hphase⟩:=continuous_argument_real (fun _=>z) continuous_const (fun _=>hzn)
    have hb : phaseExp (q 0)=z := by simpa [phaseExp,hz] using hphase 0
    exact ⟨k,q 0,fun x=>by rw [h,phaseExp_add,phaseExp_character,hb,mul_comm]⟩

/-- Full signed-integer version with the actual global d of a single
continuous argument. The function is literally the zpow on the circle. -/
theorem exact_circle_every_integer_power (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ k : ℤ,∃ b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp ((k:ℝ)*x+b)) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧ (∀ x,phaseExp (p x)=f (x:AddCircle T)) ∧
      BddAbove (Set.range (phaseDefect p)) ∧ 0<globalDefect p ∧
      ∀ n : ℤ, Real.exp 1≤Real.log (2+|(n:ℝ)| *globalDefect p) →
      ENNReal.ofReal (Real.log (2+|(n:ℝ)| *globalDefect p)/
        (4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *globalDefect p)))^2))≤
          wienerNorm (intPower f (nonzero_of_unit f hunit) n)^8 := by
  have hna' : ¬∃ a b:ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp (a*x+b) :=
    fun h=>hna ((affine_circle_integer f).mp h)
  obtain ⟨p,hp,hlift,hB,hD,_⟩:=FourierCircleGlobal.circle_global_every_power f hunit hna'
  exact ⟨p,hp,hlift,hB,hD,circle_global_integer_of_lift f p hp hlift hB (nonzero_of_unit f hunit)⟩

end FourierIntegerPowers

end
end FourierBank
