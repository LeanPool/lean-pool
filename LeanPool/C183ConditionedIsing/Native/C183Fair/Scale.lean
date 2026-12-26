/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.Tail
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Growth

/-! Exact positive low-temperature activation and the two true physical
remainder scales relative to E2. -/

@[expose] public section

namespace C183Fair
noncomputable section

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
/-- The activation energy `12 * J - 8 * t` in the leading current coefficient. -/
def criticalActivation (J t : ℝ) : ℝ := 12*J-8*t

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
/-- The side length times the Boltzmann factor for the leading activation energy. -/
def criticalNativeScale (β J t : ℝ) (L : ℕ) : ℝ :=
  (L:ℝ)*Real.exp (-β*criticalActivation J t)

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
/-- The thermal factor multiplying the activation Boltzmann factor in the exact quantum. -/
def quantumAttenuation (β t : ℝ) : ℝ :=
  let q := Real.exp (-4*β*t)
  (1-q)^2*(1-q^2)

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem actual_quantum_exact_critical_factorization (β J t : ℝ) :
    quantum β J t=Real.exp (-β*criticalActivation J t)*quantumAttenuation β t := by
  let q := Real.exp (-4*β*t)
  let E := Real.exp (-β*criticalActivation J t)
  let B := Real.exp (-12*β*J)
  have ex8 : B*Real.exp (8*β*t)=E := by
    unfold B E criticalActivation; rw [←Real.exp_add]; congr 1; ring
  have ex (n : ℕ) (x : ℝ) (h : -12*β*J+x= -β*criticalActivation J t+(-4*β*t)*(n:ℝ)) :
      B*Real.exp x=E*q^n := by
    unfold B E q
    rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, h]
    congr 1
    ring
  have e0 := ex 4 (-(8*β*t)) (by unfold criticalActivation; norm_num; ring)
  have e1 := ex 1 (4*β*t) (by unfold criticalActivation; norm_num; ring)
  have e2 := ex 3 (-(4*β*t)) (by unfold criticalActivation; norm_num; ring)
  unfold quantum
  rw [Real.sinh_eq,Real.sinh_eq]
  change 2*B*((Real.exp (8*β*t)-Real.exp (-(8*β*t)))/2-
    2*((Real.exp (4*β*t)-Real.exp (-(4*β*t)))/2))=E*((1-q)^2*(1-q^2))
  calc
    _=B*Real.exp (8*β*t)-B*Real.exp (-(8*β*t))-
       2*(B*Real.exp (4*β*t))+2*(B*Real.exp (-(4*β*t))) := by ring
    _=_ := by rw [ex8,e0,e1,e2]; ring

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem actual_quantum_nonneg_and_critical_bound {β J t : ℝ} (b : 0 ≤ β) (t0 : 0 ≤ t) :
    0≤quantum β J t ∧ quantum β J t≤Real.exp (-β*criticalActivation J t) := by
  let q := Real.exp (-4*β*t)
  have q0 : 0≤q := Real.exp_nonneg _
  have q1 : q≤1 := by
    unfold q
    rw [←Real.exp_zero,Real.exp_le_exp]
    nlinarith only [mul_nonneg b t0]
  have q2 : q^2≤1 := by simpa using pow_le_pow_left₀ q0 q1 2
  have q3 : (1-q)^2≤1 := by simpa using pow_le_pow_left₀ (sub_nonneg.mpr q1) (by linarith : 1-q≤1) 2
  have Att : 0≤quantumAttenuation β t ∧ quantumAttenuation β t≤1 := by
    change 0≤(1-q)^2*(1-q^2) ∧ (1-q)^2*(1-q^2)≤1
    refine ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr q2),?_⟩
    have v := mul_le_mul q3 (show 1-q^2≤1 by nlinarith only [sq_nonneg q])
      (sub_nonneg.mpr q2) (by norm_num)
    linarith
  rw [actual_quantum_exact_critical_factorization]
  exact ⟨mul_nonneg (Real.exp_nonneg _) Att.1, mul_le_of_le_one_right (Real.exp_nonneg _) Att.2⟩

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem actual_quantum_critical_ratio_tends_one {J t : ℝ} (tp : 0 < t) :
    Tendsto (fun β : ℝ=>quantum β J t/Real.exp (-β*criticalActivation J t)) atTop (𝓝 1) := by
  have e : Tendsto (fun β : ℝ=>Real.exp (-4*β*t)) atTop (𝓝 0) := by
    have r : Tendsto (fun β : ℝ=>(4*t)*β) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (show 0<4*t by positivity)).mpr tendsto_id
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp r).congr
    intro β
    change Real.exp (-((4*t)*β))=_
    congr 1
    ring
  have a := ((tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub e).pow 2
  have b := (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1)).sub (e.pow 2)
  have c : Tendsto (fun β : ℝ=>quantumAttenuation β t) atTop (𝓝 1) := by
    simpa [quantumAttenuation] using a.mul b
  apply c.congr
  intro β
  rw [actual_quantum_exact_critical_factorization, mul_comm,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
/-- The ratio of the higher-perimeter fluctuation bound to the leading critical scale. -/
def highCriticalRatio (β J t : ℝ) : ℝ :=
  8*64^8*Real.exp (-β*(4*(J-t)))

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
/-- The ratio of the repeated-occurrence fluctuation bound to the leading critical scale. -/
def multiCriticalRatio (β J : ℝ) : ℝ :=
  (8*Real.exp 1*Real.exp 1*nativeSiteConstant 1*(2/(1-Real.exp (-(1/28:ℝ))))^2*
    Real.exp 1*16*64^4*Real.exp 4)*
    ((16*(⌈β^2⌉₊:ℝ)+1)^2*Real.exp (-β*(4*J)))

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem exact_native_remainder_scales_at_critical_activation (β J t : ℝ) (L : ℕ) :
    nativeHighFluctuationScale β J t L=criticalNativeScale β J t L*highCriticalRatio β J t ∧
    nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t=
      criticalNativeScale β J t L*multiCriticalRatio β J := by
  constructor
  · unfold nativeHighFluctuationScale nativeHighOneMarkScale nativeHighActivation
      criticalNativeScale
      criticalActivation highCriticalRatio
    rw [show -β*(16*J-12*t)=-β*(12*J-8*t)+(-β*(4*(J-t))) by ring,Real.exp_add]
    ring
  · rw [actual_multi_scale_exact_temperature]
    unfold criticalNativeScale criticalActivation multiCriticalRatio
    rw [show -β*(2*(8*J-4*t))=-β*(12*J-8*t)+(-β*(4*J)) by ring,Real.exp_add]
    ring

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem true_high_critical_ratio_vanishes {J t : ℝ} (gap : t < J) :
    Tendsto (fun β : ℝ=>highCriticalRatio β J t) atTop (𝓝 0) := by
  have dp : 0<4*(J-t) := by linarith
  have r : Tendsto (fun β : ℝ=>(4*(J-t))*β) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos dp).mpr tendsto_id
  have e : Tendsto (fun β : ℝ=>Real.exp (-β*(4*(J-t)))) atTop (𝓝 0) := by
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp r).congr
    intro β
    change Real.exp (-((4*(J-t))*β))=_
    congr 1
    ring
  simpa [highCriticalRatio] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(8*64^8:ℝ)) atTop (𝓝 (8*64^8))).mul e

open Classical Finset Filter Topology C183Dipole C183Gradient C183LogLaw C183First in
open C183Local C183Reach C183Screened in
theorem true_multi_critical_ratio_vanishes {J : ℝ} (Jp : 0 < J) :
    Tendsto (fun β : ℝ=>multiCriticalRatio β J) atTop (𝓝 0) := by
  let C : ℝ := 8*Real.exp 1*Real.exp 1*nativeSiteConstant 1*(2/(1-Real.exp (-(1/28:ℝ))))^2*
    Real.exp 1*16*64^4*Real.exp 4
  have C0 : 0≤C := by unfold C nativeSiteConstant; positivity
  have lim : Tendsto (fun β : ℝ=>β^4*Real.exp (-β*(4*J))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (4*J) (by positivity)
    simpa [Real.rpow_natCast,mul_comm] using h
  have upper : Tendsto (fun β : ℝ=>C*33^2*(β^4*Real.exp (-β*(4*J)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ=>C*33^2) atTop (𝓝 (C*33^2))).mul lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun β=>by unfold multiCriticalRatio nativeSiteConstant; positivity)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with β β1
    have b : 1≤β^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr β1) (show 0≤β+1 by linarith)]
    have top := (Nat.ceil_lt_add_one (sq_nonneg β)).le
    have l : 16*(⌈β^2⌉₊:ℝ)+1≤33*β^2 := by linarith
    have sq : (16*(⌈β^2⌉₊:ℝ)+1)^2≤(33*β^2)^2 := pow_le_pow_left₀ (by positivity) l 2
    change C*((16*(⌈β^2⌉₊:ℝ)+1)^2*Real.exp (-β*(4*J)))≤_
    calc
      _≤C*((33*β^2)^2*Real.exp (-β*(4*J))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq (Real.exp_nonneg _)) C0
      _=_ := by ring

end
end C183Fair
