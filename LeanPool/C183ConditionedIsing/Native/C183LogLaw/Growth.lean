/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Transfer

/-! Unconditioned quantitative strict odds in the fair cold regime once
the proved physical fluctuation scale is bounded. -/

@[expose] public section

namespace C183LogLaw
noncomputable section

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem native_scale_exact_temperature (β J t : ℝ) (L : ℕ) :
    nativeEmptyFluctuationScale β J t L=
      ((8*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*(2/(1-Real.exp (-(1/28:ℝ))))^2) *
        ((L:ℝ)*Real.exp (-β*(8*J-4*t))) := by
  unfold nativeEmptyFluctuationScale foldedEnvelopeMass screenedAmplitude
  ring

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
private theorem exp_minus_one_le_twice {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    Real.exp x-1≤2*x := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=x) (by rwa [Real.norm_eq_abs,abs_of_nonneg x0])
  simp only [Real.norm_eq_abs,abs_of_nonneg x0] at h
  have q := (le_abs_self (Real.exp x-1-x)).trans h
  nlinarith only [q,mul_nonneg x0 (sub_nonneg.mpr x1)]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem physical_cubic_phase_error_smaller_than_exponential {J t s : ℝ}
    (gap : t < J) (s0 : 0 ≤ s) :
    ∀ᶠ β : ℝ in atTop,0≤β ∧
      4*cubicPhaseError β J t*(1+Real.exp β)≤Real.exp (-s*β) := by
  let α := (J-t)/4
  have ap : 0<α := by unfold α; linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((s+2)/α),
    eventually_ge_atTop (Real.log 4),eventually_ge_atTop (Real.log 144)] with β b ba b4 b144
  have β0 : 0≤β := by linarith
  have hα : s+2≤β*α := (div_le_iff₀ ap).mp ba
  have hβ3 : β^2≤β^3 := by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr b)]
  have per : (s+2)*β≤α*β^3 := by
    calc
      _≤(β*α)*β := mul_le_mul_of_nonneg_right hα β0
      _=α*β^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_left hβ3 ap.le
  have slog : Real.log 4 ≤ (J-t)/2*β^3 := by
    have hh := mul_nonneg (show 0≤s+1 by linarith) β0
    have h3 := mul_nonneg ap.le (pow_nonneg β0 3)
    change _≤(J-t)/2*β^3
    have ae : (J-t)/2=2*α := by unfold α; ring
    rw [ae]
    nlinarith only [b4,hh,h3,per]
  have small : 4*Real.exp (-((J-t)/2)*β^3)≤1 := by
    rw [←Real.exp_log (show (0:ℝ)<4 by norm_num),←Real.exp_add,←Real.exp_zero,Real.exp_le_exp]
    linarith
  have long : cubicLongError β J t≤16*Real.exp (-α*β^3) := by
    unfold cubicLongError
    have h := exp_minus_one_le_twice (by positivity : 0≤4*Real.exp (-((J-t)/2)*β^3)) small
    have m : Real.exp (-((J-t)/2)*β^3)≤Real.exp (-α*β^3) := by
      apply Real.exp_le_exp.mpr
      have ae : (J-t)/2=2*α := by unfold α; ring
      rw [ae]
      nlinarith only [mul_nonneg ap.le (pow_nonneg β0 3)]
    linarith only [h,m]
  have short : phaseWrongError β J t = 2*Real.exp (-α*β^3) := rfl
  have ex : (1:ℝ)≤Real.exp β := by simpa using Real.exp_le_exp.mpr β0
  have E : cubicPhaseError β J t≤18*Real.exp (-α*β^3) := by
    unfold cubicPhaseError
    linarith only [short,long]
  refine ⟨β0,?_⟩
  calc
    _≤4*(18*Real.exp (-α*β^3))*(2*Real.exp β) := by
      gcongr
      linarith
    _=144*Real.exp (-α*β^3+β) := by rw [Real.exp_add]; ring
    _=Real.exp (Real.log 144+(-α*β^3+β)) := by
      rw [Real.exp_add (Real.log 144),Real.exp_log (by norm_num)]
    _≤_ := Real.exp_le_exp.mpr (by nlinarith only [per,b144])

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem eventual_actual_strict_odds_transfer_at_every_exponential_precision
    {J t K σ s : ℝ} (t0 : 0 ≤ t) (gap : t < J) (s0 : 0 ≤ s) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (scale : ∀ᶠ β : ℝ in atTop, nativeEmptyFluctuationScale β J t (Lβ β) ≤ σ) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L],L=Lβ β→∀ (r : ⌈β^2⌉₊≤L),
      gridEvent (fun _ : Site L=>fairMark) (fun a=>
        Real.exp (-s*β)<nativeTieProbability β J t (curryMarks a) ∨
        Real.exp (-s*β)<
          |actualOdds β J t (curryMarks a)-actualEmptyLogOdds β J t (curryMarks a) r|)≤
        4/(L:ℝ)^3+2*Real.exp (-2*β^2/σ^2) := by
  filter_upwards [fair_actual_cubic_phase_and_unrestricted_odds_tail t0 gap Lβ volume,scale,
      physical_cubic_phase_error_smaller_than_exponential gap s0] with β h sc precision
  intro L inst eq r
  subst L
  obtain ⟨b,pr⟩ := precision
  have ex1 : Real.exp (-s*β)≤1 := by
    rw [←Real.exp_zero,Real.exp_le_exp]
    linarith only [mul_nonneg s0 b]
  have sm : cubicPhaseError β J t*(1+Real.exp β)≤1/2 := by linarith only [pr,ex1]
  have pc : cubicPhaseError β J t≤4*cubicPhaseError β J t*(1+Real.exp β) := by
    have nn := cubic_phase_error_nonneg β J t
    have hp := mul_nonneg nn (Real.exp_pos β).le
    nlinarith only [nn,hp]
  refine ((included_grid_events ?_).trans (h _ rfl r β b sm)).trans ?_
  · intro a z
    exact z.imp (lt_of_le_of_lt (pc.trans pr)) (lt_of_le_of_lt pr)
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    have c := native_empty_fluctuation_scale_pos (L:=Lβ β) β J t
    have q := pow_le_pow_left₀ c.le sc 2
    have nn : 0≤2*β^2 := by positivity
    rw [show -2*β^2=-(2*β^2) by ring,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left nn (sq_pos_of_pos c) q

end
end C183LogLaw
