/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierExactMain
public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Global phase defect bounds for circle maps -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierCircleGlobal
open scoped Real
open MeasureTheory FourierMeasureTransfer FourierHitCover FourierGlobalDefect
    FourierDiagonalInduction FourierCircleCoefficients FourierExactMain FourierExactSeriesTransfer
        FourierM8Exponent
local notation "T" => (2*Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

/-- Every continuous lift of a circle map has bounded translation defect,
because its linear carrier leaves a continuous periodic remainder. -/
theorem circle_defect_bounded (f : C(AddCircle T, ℂ)) (p : ℝ → ℝ)
    (hp : Continuous p) (hlift : ∀ x, phaseExp (p x) = f (x : AddCircle T)) :
    BddAbove (Set.range (phaseDefect p)) := by
  let a := (p T-p 0)/T
  let q := fun x : ℝ=>p x-a*x
  have he (x:ℝ) : phaseExp (p (x+T))=phaseExp (p x) := by
    rw [hlift,hlift,AddCircle.coe_add_period]
  have hd := lift_difference_constant (fun x=>p (x+T)) p
      (hp.comp (continuous_id.add continuous_const)) hp he
  have ha : a*T=p T-p 0 := div_mul_cancel₀ _ (by positivity)
  have hper : Function.Periodic q T := by
    intro x
    dsimp [q]
    have h:=hd x
    simp only [zero_add] at h
    nlinarith [ha]
  have hq : Continuous q := hp.sub (continuous_const.mul continuous_id)
  have hper' : Function.Periodic (fun x=>|q x|) T := fun x=>congrArg abs (hper x)
  obtain ⟨C,hC⟩ := (hper'.compact_of_continuous (by positivity) hq.abs).bddAbove
  have hbound (x:ℝ) : |q x|≤C := hC (Set.mem_range_self x)
  apply bounded_range p (4*C)
  intro t
  apply defect_le_of_pair
  intro x y
  have he' : incr p t x-incr p t y=q (x+t)-q x-q (y+t)+q y := by
    simp only [incr,q]
    ring
  rw [he']
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hbound (x+t))).1,(abs_le.mp (hbound x)).2,
    (abs_le.mp (hbound (y+t))).2,(abs_le.mp (hbound y)).1],
    by linarith [(abs_le.mp (hbound (x+t))).2,(abs_le.mp (hbound x)).1,
    (abs_le.mp (hbound (y+t))).1,(abs_le.mp (hbound y)).2]⟩

/-- Exact theorem with d = the global supremum used in the manuscript.
All positive powers are covered, including infinite Wiener norm. -/
theorem circle_global_every_power (f : C(AddCircle T, ℂ)) (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ a b : ℝ,∀ x:ℝ,f (x:AddCircle T)=phaseExp (a*x+b)) :
    ∃ p : ℝ→ℝ, UniformContinuous p ∧
      (∀ x,phaseExp (p x)=f (x:AddCircle T)) ∧
      BddAbove (Set.range (phaseDefect p)) ∧ 0<globalDefect p ∧
      ∀ n : ℕ, Real.exp 1≤Real.log (2+(n:ℝ)*globalDefect p) →
      ENNReal.ofReal (Real.log (2+(n:ℝ)*globalDefect p)/
        (4*realLineConstant*(Real.log (Real.log (2+(n:ℝ)*globalDefect p)))^2))≤wienerNorm
            (f^n)^8 := by
  classical
  obtain ⟨p,hp,hlift⟩:=circle_lift f hunit
  have hB:=circle_defect_bounded f p hp.continuous hlift
  have hn : ¬∃ a b : ℝ,∀ x,p x=a*x+b := by
    rintro ⟨a,b,h⟩
    exact hna ⟨a,b,fun x=>by rw [←hlift,h x]⟩
  have hD : 0<globalDefect p := lt_of_le_of_ne (global_nonneg p hp hB)
    (Ne.symm (fun hzero=>hn ((global_zero_iff_affine p hp hB).mp hzero)))
  refine ⟨p,hp,hlift,hB,hD,?_⟩
  intro n hl
  by_cases hs : Summable (fun k=>‖AddCircle.fourierCoeff (f^n) k‖)
  · let c : ℤ→ℂ := AddCircle.fourierCoeff (f^n)
    let μ := spectralMeasure c
    let : IsFiniteMeasure μ := spectralMeasure_finite c hs
    let M := ∑' k,‖c k‖
    let q := fun x=>(n:ℝ)*p x
    have hf (x:ℝ) : phaseExp (q x)=∑' k,c k*χ x (k:ℝ) := by
      unfold q c
      rw [phaseExp_nsmul,hlift,←pow_apply]
      exact circle_series_identity (f^n) hs x
    have hM : 1≤M :=
        norm_sum_ge_one c hs (by rw [←hf 0]; unfold phaseExp; rw [Complex.norm_exp]; simp)
    have hm : μ Set.univ≤ENNReal.ofReal M := le_of_eq (spectralMeasure_mass c hs)
    have ha (x:ℝ) : phaseExp (q x)=maskedFourier μ (spectralPhase c) (fun _=>1) x := by
      rw [hf,spectralMeasure_transform]
    have hq : UniformContinuous q := uniform_scaled p hp _
    let K := realLineConstant*M^8*(Real.log (2*M))^2
    have H := real_line_m8 μ M q hM hm (spectralPhase c) (spectralPhase_measurable c)
        (spectralPhase_norm c) hq ha
    have hpoint (t:ℝ) : phaseDefect q t≤Real.exp K-2 := by
      have Ht := Real.exp_le_exp.mpr (H t)
      rw [Real.exp_log (by linarith [defect_nonneg q hq t] : 0<2+phaseDefect q t)] at Ht
      exact le_sub_iff_add_le.mpr (by linarith)
    have hlog : Real.log (2+globalDefect q)≤K := by
      have hh := log_global_of_pointwise q hq (Real.exp K-2) hpoint
      convert hh using 1
      rw [show 2+(Real.exp K-2)=Real.exp K by ring,Real.log_exp]
    have hscale : globalDefect q=(n:ℝ)*globalDefect p := by
      unfold q
      rw [global_scale p hp hB,abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hscale] at hlog
    have hh:=invert_m8 M realLineConstant _ hM realLineConstant_ge_one hl hlog
    simp only [wienerNorm,hs,ite_true]
    rw [←ENNReal.ofReal_pow (tsum_nonneg (fun _=>norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hh
  · simp only [wienerNorm,hs,ite_false]
    simp
end FourierCircleGlobal

end
end FourierBank
