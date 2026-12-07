/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ExteriorExponents

/-! Simultaneous parameter choices, including the diverging modulation bound.
Write w=t^6, b=t^4=w^(2/3), rho=t^7=w^(7/6), eta=C*t^12=C*w².
For all sufficiently small positive t followed by sufficiently small positive
delta the two normal matching and deep-decay gaps are negative and the total
normal mass growth is smaller than *any given* transverse rate c*w. -/

@[expose] public section
noncomputable section
namespace U22P
open Filter Real Set U22V.Laguerre
open scoped Topology

private def guard (P : ℝ) := 1/(32*(1+P)^2)

private theorem normal_zero_gap {P C t : ℝ} (hP : 0 ≤ P) (ht : 0 < t) (htu : t ≤ 1)
    (hs : 6 * C * t + C ^ 2 * t ^ 9 < guard P) :
    normalExponent (1+P/t^4) (t^4) 0 (t^7) (C*t^12) < 0 := by
  let K := 1+P/t^4
  let d := dStep K
  have hk : 1≤K := by dsimp [K]; have := div_nonneg hP (pow_nonneg ht.le 4); linarith
  have hk' : 0<K := zero_lt_one.trans_le hk
  have hd : 0<d := by dsimp [d,dStep,radiusStep]; positivity
  have hu : d≤1 := by
    dsimp [d,dStep,radiusStep]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (K-1)]
  have t4 : t^4≤1 := pow_le_one₀ ht.le htu
  have dk : d=t^8/(32*(t^4+P)^2) := by
    dsimp [d,dStep,radiusStep,K]; field_simp
  have dl : guard P*t^8 ≤ d := by
    rw [dk,guard]; rw [one_div,inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have z : t^4+P ≤ 1+P := by linarith
    gcongr
  have logd := Real.one_sub_inv_le_log_of_pos (add_pos zero_lt_one hd)
  have logd' : d/2 ≤ 1-(1+d)⁻¹ := by
    rw [show 1-(1+d)⁻¹=d/(1+d) by field_simp; ring,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hu)]
  have logq : Real.log (qStep K) ≤ -(guard P*t^8)/2 := by
    rw [qStep,Real.log_inv]; change -Real.log (1+d) ≤ _
    linarith
  change normalExponent K (t^4) 0 (t^7) (C*t^12) < 0
  unfold normalExponent
  simp only [mul_zero,zero_mul,zero_div,add_zero,zero_add]
  nlinarith only [mul_le_mul_of_nonneg_left logq (show 0≤2*t^7 by positivity),
    mul_lt_mul_of_pos_right hs (pow_pos ht 15)]

/-- Quantifiers reflect the manuscript's ordered choice: first pick the
positive geometric parameter t, then fix a strictly positive slope δ.
The 1/2 Cauchy radius is sufficient here (the contour width H is fixed). -/
theorem compatible_geometry {P C c H S : ℝ} (hP : 0 ≤ P) (hc : 0 < c) (hH : 0 < H) (hS : 0 < S) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ t^4<S ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ δ<t^12 ∧
        normalExponent (1+P/t^4) (t^4) δ (t^7) (C*t^12) < 0 ∧
        cropExp (t^4) (C*t^12) (1/2) H δ (t^7) < 0 ∧
        deepExp (t^4) (C*t^12) (1/2) S δ (t^7) < 0 ∧
        fullExp (t^4) (C*t^12) (1/2) δ (t^7) < c*t^6 := by
  let J (t : ℝ) := 2*t*Real.log 2 + 6*C*t^10+13*t^2+C^2*t^18
  have eq (t : ℝ) : fullExp (t^4) (C*t^12) (1/2) 0 (t^7)=t^6*J t := by
    dsimp [fullExp,stripCost,stripSlope,J]
    norm_num; ring
  have ce (t : ℝ) : cropExp (t^4) (C*t^12) (1/2) H 0 (t^7) =
      t^6*J t-H^2+4*t^4*H := by
    rw [←eq]; unfold fullExp cropExp stripCost stripSlope; norm_num; ring
  have de (t : ℝ) : deepExp (t^4) (C*t^12) (1/2) S 0 (t^7) =
      t^6*J t-(S-t^4)^2/2 := by rw [deepExp,eq]
  have eventual {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (h : f 0 < a) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, f t < a :=
    (hf.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  have g0 : 0<guard P := by unfold guard; positivity
  have eh := eventual (f:=fun t => 6*C*t+C^2*t^9) (by fun_prop) (a:=guard P) (by simpa using g0)
  have eJ := eventual (f:=J) (by dsimp [J]; fun_prop) (a:=c) (by simpa [J] using hc)
  have ec := eventual (f:=fun t => t^6*J t-H^2+4*t^4*H) (by dsimp [J]; fun_prop) (a:=0)
    (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub]
      nlinarith [sq_pos_of_pos hH])
  have ed := eventual (f:=fun t => t^6*J t-(S-t^4)^2/2) (by dsimp [J]; fun_prop) (a:=0)
    (by simp; nlinarith [sq_pos_of_pos hS])
  have eu := eventual (f:=id) continuous_id (a:=1) zero_lt_one
  have es := eventual (f:=fun t : ℝ => t^4) (by fun_prop) (a:=S) (by simpa using hS)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),eh,eJ,ec,ed,eu,
      es] with t ht hguard hJ hcrop hdeep htu hS'
  change 0<t at ht
  have ef : fullExp (t^4) (C*t^12) (1/2) 0 (t^7)<c*t^6 := by
    rw [eq, mul_comm]; exact mul_lt_mul_of_pos_right hJ (pow_pos ht _)
  rw [←ce] at hcrop; rw [←de] at hdeep
  refine ⟨ht,hS',?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    eventual continuous_id (a:=t^12) (pow_pos ht _),
    eventual (f:=fun δ => normalExponent (1+P/t^4) (t^4) δ (t^7) (C*t^12))
      (by unfold normalExponent; fun_prop) (normal_zero_gap hP ht htu.le hguard),
    eventual (f:=fun δ => cropExp (t^4) (C*t^12) (1/2) H δ
        (t^7)) (by unfold cropExp; fun_prop) hcrop,
    eventual (f:=fun δ => deepExp (t^4) (C*t^12) (1/2) S δ
        (t^7)) (by unfold deepExp fullExp; fun_prop) hdeep,
    eventual (f:=fun δ => fullExp (t^4) (C*t^12) (1/2) δ (t^7)) (by unfold fullExp; fun_prop) ef]
    with δ hδ hB hn hc' hd hf
  exact ⟨hδ,hB,hn,hc',hd,hf⟩

end U22P
