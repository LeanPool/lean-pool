/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierPrintedRate
public import LeanPool.BeurlingHelson.FourierCircleGlobal

/-! # Power rate for a given circle lift -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierGivenCircleLift
open MeasureTheory FourierHitCover FourierGlobalDefect FourierDiagonalInduction FourierExactMain
open FourierCircleGlobal FourierIntegerPowers FourierPrintedRate
open scoped ENNReal
local notation "T" => (2*Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

/-- Corollary 2 with the user's literal given continuous circle lift and its
actual global translation defect, rather than an existentially chosen gap. -/
theorem given_circle_lift_every_power_printed_rate
    (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (p : ℝ → ℝ) (hp : Continuous p) (hlift : ∀ x, phaseExp (p x) = f (x : AddCircle T))
    (hna : ¬∃ a b:ℝ,∀ x,p x=a*x+b) :
    BddAbove (Set.range (phaseDefect p)) ∧ 0<globalDefect p ∧
      ∀ n:ℤ,Real.exp (Real.exp 1)≤|(n:ℝ)| *globalDefect p→
      ENNReal.ofReal (((4*realLineConstant)⁻¹)^(1/8:ℝ) *
        (Real.log (|(n:ℝ)| *globalDefect p)/
          (Real.log (Real.log (3+|(n:ℝ)| *globalDefect p)))^2)^(1/8:ℝ))≤
      ∑' k,ENNReal.ofReal ‖AddCircle.fourierCoeff (intPower f (nonzero_of_unit f hunit) n) k‖ := by
  obtain ⟨q,hq,hqlift⟩:=circle_lift f hunit
  have hconst:=lift_difference_constant p q hp hq.continuous
      (fun x=>(hlift x).trans (hqlift x).symm)
  have heq : p=fun x=>q x+(p 0-q 0) := by
    funext x
    linarith [hconst x]
  have hpu : UniformContinuous p := by rw [heq]; exact hq.add uniformContinuous_const
  have hB := circle_defect_bounded f p hp hlift
  have hd : 0<globalDefect p := lt_of_le_of_ne (global_nonneg p hpu hB)
    (Ne.symm (fun hzero=>hna ((global_zero_iff_affine p hpu hB).mp hzero)))
  have hpowers:=circle_global_integer_of_lift f p hpu hlift hB (nonzero_of_unit f hunit)
  refine ⟨hB,hd,?_⟩
  intro n hn
  let x := |(n:ℝ)| *globalDefect p
  have hl : Real.exp 1≤Real.log (2+x) := by
    have hh := Real.log_le_log (Real.exp_pos _) (show Real.exp (Real.exp 1)≤2+x by linarith)
    simpa only [Real.log_exp] using hh
  let g := intPower f (nonzero_of_unit f hunit) n
  rw [←wienerNorm_eq_ennreal_tsum g]
  classical
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff g k‖)
  · let M := ∑' k,‖AddCircle.fourierCoeff g k‖
    have hM : 0≤M := tsum_nonneg (fun _=>norm_nonneg _)
    have H:=hpowers n hl
    change ENNReal.ofReal
        (Real.log (2+x)/(4*realLineConstant*(Real.log (Real.log (2+x)))^2))≤wienerNorm g^8 at H
    simp only [wienerNorm,hs,ite_true] at H
    rw [←ENNReal.ofReal_pow hM] at H
    have HH : Real.log (2+x)/(4*realLineConstant*(Real.log (Real.log (2+x)))^2)≤M^8 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
    have hrate:=printed_rate_scalar x M realLineConstant hn hM realLineConstant_ge_one HH
    simp only [wienerNorm,hs,ite_true]
    exact ENNReal.ofReal_le_ofReal hrate
  · simp only [wienerNorm,hs,ite_false]
    exact le_top

end FourierGivenCircleLift

end
end FourierBank
