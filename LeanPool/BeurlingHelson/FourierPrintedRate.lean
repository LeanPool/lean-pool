/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierIntegerPowers

/-! # Explicit growth rate for powers of circle maps -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierPrintedRate
open MeasureTheory FourierHitCover FourierGlobalDefect FourierDiagonalInduction FourierExactMain
    FourierIntegerPowers
open scoped Real ENNReal
local notation "T" => (2*Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

/-- Literal extended-nonnegative Fourier sum equals the Wiener norm definition,
including nonsummable series. -/
theorem wienerNorm_eq_ennreal_tsum (f : C(AddCircle T, ℂ)) :
    wienerNorm f=∑' k,ENNReal.ofReal ‖AddCircle.fourierCoeff f k‖ := by
  classical
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff f k‖)
  · simp only [wienerNorm,hs,ite_true]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) hs
  · simp only [wienerNorm,hs,ite_false]
    symm
    let a : ℤ→NNReal := fun k => ‖AddCircle.fourierCoeff f k‖₊
    have h : ¬Summable (fun k=>(a k:ℝ)) := by simpa only [a,coe_nnNorm] using hs
    have hh := ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr h
    simpa only [a,ofReal_norm,eNorm_eq_nnNorm] using hh

/-- The eighth-root formulation of the inverse bound, with exactly the
log/loglog arguments printed in the manuscript. -/
theorem printed_rate_scalar (x M C : ℝ) (hx : Real.exp (Real.exp 1) ≤ x)
    (hM : 0 ≤ M) (hC : 1 ≤ C)
    (H : Real.log (2 + x) / (4 * C * (Real.log (Real.log (2 + x))) ^ 2) ≤ M ^ 8) :
    ((4*C)⁻¹)^(1/8:ℝ) * (Real.log x/(Real.log (Real.log (3+x)))^2)^(1/8:ℝ) ≤ M := by
  have hx0 : 0<x := (Real.exp_pos _).trans_le hx
  have hl : Real.exp 1≤Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    simpa only [Real.log_exp] using h
  have hlog0 : 0<Real.log x := (Real.exp_pos 1).trans_le hl
  have hL : Real.log x≤Real.log (2+x) := Real.log_le_log hx0 (by linarith)
  have hL' : Real.log (2+x)≤Real.log (3+x) := Real.log_le_log (by linarith) (by linarith)
  have hll0 : 0<Real.log (Real.log (2+x)) := by
    have hh : 1≤Real.log (Real.log (2+x)) := calc
      _=Real.log (Real.exp 1):=by rw [Real.log_exp]
      _≤_:=Real.log_le_log (Real.exp_pos _) (hl.trans hL)
    linarith
  have hll : Real.log (Real.log (2+x))≤Real.log (Real.log (3+x)) :=
    Real.log_le_log (hlog0.trans_le hL) hL'
  have hll1 : 0<Real.log (Real.log (3+x)) := hll0.trans_le hll
  have hC0 : 0<C := by linarith
  have hden : 0<4*C*(Real.log (Real.log (2+x)))^2:=by positivity
  have hden' : 0<4*C*(Real.log (Real.log (3+x)))^2:=by positivity
  have hds : 4*C*(Real.log (Real.log (2+x)))^2≤4*C*(Real.log (Real.log (3+x)))^2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ hll0.le hll1.le).mpr hll) (by positivity)
  have hR : Real.log x/(4*C*(Real.log (Real.log (3+x)))^2)≤M^8 := calc
    _≤Real.log x/(4*C*(Real.log (Real.log (2+x)))^2):=
      div_le_div_of_nonneg_left hlog0.le hden hds
    _≤_:=div_le_div_of_nonneg_right hL hden.le
    _≤_:=H
  have hR0 : 0≤Real.log x/(4*C*(Real.log (Real.log (3+x)))^2) := by positivity
  have hh:=Real.rpow_le_rpow hR0 hR (by norm_num : 0≤(1/8:ℝ))
  rw [←Real.rpow_natCast_mul hM] at hh
  norm_num at hh
  have he : (4*C)⁻¹ * (Real.log x/(Real.log (Real.log (3+x)))^2)=
      Real.log x/(4*C*(Real.log (Real.log (3+x)))^2) := by ring
  rw [←Real.mul_rpow (by positivity) (by positivity),he]
  simpa using hh

theorem circle_every_power_printed_rate (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ k : ℤ,∃ b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp ((k:ℝ)*x+b)) :
    ∃ d>0,∀ n : ℤ, Real.exp (Real.exp 1)≤|(n:ℝ)| *d →
      ENNReal.ofReal (((4*realLineConstant)⁻¹)^(1/8:ℝ) *
        (Real.log (|(n:ℝ)| *d)/(Real.log (Real.log (3 + |(n:ℝ)| *d)))^2)^(1/8:ℝ)) ≤
        ∑' k, ENNReal.ofReal
          ‖AddCircle.fourierCoeff (intPower f (nonzero_of_unit f hunit) n) k‖ := by
  obtain ⟨p,hp,hlift,hB,hd,h⟩ := exact_circle_every_integer_power f hunit hna
  refine ⟨globalDefect p,hd,?_⟩
  intro n hn
  let x := |(n:ℝ)| *globalDefect p
  have hx0 : 0<x := (Real.exp_pos _).trans_le hn
  have hl : Real.exp 1≤Real.log (2+x) := by
    have hh := Real.log_le_log (Real.exp_pos _) (show Real.exp (Real.exp 1)≤2+x by linarith)
    simpa only [Real.log_exp] using hh
  let g:=intPower f (nonzero_of_unit f hunit) n
  rw [←wienerNorm_eq_ennreal_tsum g]
  classical
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff g k‖)
  · let M := ∑' k,‖AddCircle.fourierCoeff g k‖
    have hM : 0≤M := tsum_nonneg (fun _=>norm_nonneg _)
    have H := h n hl
    change ENNReal.ofReal
        (Real.log (2+x)/(4*realLineConstant*(Real.log (Real.log (2+x)))^2))≤wienerNorm g^8 at H
    simp only [wienerNorm,hs,ite_true] at H
    rw [←ENNReal.ofReal_pow hM] at H
    have HH : Real.log (2+x)/(4*realLineConstant*(Real.log (Real.log (2+x)))^2)≤M^8 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
    have hrate := printed_rate_scalar x M realLineConstant hn hM realLineConstant_ge_one HH
    simp only [wienerNorm,hs,ite_true]
    exact ENNReal.ofReal_le_ofReal hrate
  · simp only [wienerNorm,hs,ite_false]
    exact le_top

end FourierPrintedRate

end
end FourierBank
