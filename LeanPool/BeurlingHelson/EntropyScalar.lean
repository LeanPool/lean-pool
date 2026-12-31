/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Scalar Bregman inequalities for entropy bounds -/

@[expose] public section
namespace FourierBank
open Set
namespace FourierEntropyScalar

theorem bregman_shape_mono (p : ℝ) (hp : 1 < p) :
    MonotoneOn (fun t:ℝ=>p*t^(p-1)-(p-1)*t^p) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤p-1))).sub
      (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤p)))).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : t≠0 := ht.1.ne'
    exact (((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl ht0)).const_mul p).sub
      ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht0)).const_mul
          (p-1))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : t≠0 := ht.1.ne'
    have hd := (((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl ht0)).const_mul p).sub
      ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht0)).const_mul (p-1))).deriv
    change 0 ≤ deriv ((fun y : ℝ => p*y^(p-1)) - (fun y : ℝ => (p-1)*y^p)) t
    rw [hd]
    have hs : t^(p-1)=t^(p-1-1)*t := by
      rw [Real.rpow_sub_one ht0 (p-1),div_mul_cancel₀ _ ht0]
    rw [hs]
    have hnon : 0≤p*(p-1)*t^(p-1-1)*(1-t) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg ht.1.le _)) (by linarith [ht.2])
    linarith

theorem half_bregman_bound (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    (p-1)/16 ≤ 1-(p+1)/(2:ℝ)^p := by
  have hlog : 5/8≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hex := Real.add_one_le_exp (Real.log 2*(p-1))
  have htwo : (2:ℝ)^p=2*Real.exp (Real.log 2*(p-1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show Real.log (2:ℝ)*p=Real.log 2+Real.log 2*(p-1) by
        ring,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have htwo_pos : 0<(2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have htwo4 : (2:ℝ)^p≤4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp2
    rw [Real.rpow_two] at hh
    norm_num at hh
    exact hh
  have hlin : (p-1)/4≤(2:ℝ)^p-p-1 := by
    rw [htwo]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (sub_nonneg.mpr hp.le)]
  have hmul : ((p-1)/16)*(2:ℝ)^p≤(p-1)/4 := by
    nlinarith [mul_le_mul_of_nonneg_left htwo4 (show 0≤(p-1)/16 by linarith)]
  have hfinal : ((p-1)/16)*(2:ℝ)^p≤(2:ℝ)^p-p-1 := hmul.trans hlin
  have hfinal' := (le_div_iff₀ htwo_pos).mpr hfinal
  convert hfinal' using 1; field_simp; ring

theorem relative_power_unit (a p : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hp : 1 < p) (hp2 : p ≤ 2) :
    (p-1)/16 ≤ 1-a^p-p*a^(p-1)*(1-a) := by
  have hmono := bregman_shape_mono p hp (show a∈Icc (0:ℝ) 1 from ⟨ha,by linarith⟩)
    (show (1/2:ℝ)∈Icc (0:ℝ) 1 from by norm_num) ha2
  have hpow : a^p=a^(p-1)*a := by
    by_cases hz : a=0
    · subst a
      simp [Real.zero_rpow (show p≠0 by linarith)]
    · rw [Real.rpow_sub_one hz,div_mul_cancel₀ _ hz]
  have hhalf : (1/2:ℝ)^(p-1) = 2/(2:ℝ)^p := by
    rw [Real.rpow_sub_one (by norm_num),Real.div_rpow (by norm_num : (0:ℝ)≤1)
        (by norm_num : (0:ℝ)≤2),Real.one_rpow]
    field_simp
  have hh2 : (1/2:ℝ)^p = 1/(2:ℝ)^p :=
    by rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2),Real.one_rpow]
  change p*a^(p-1)-(p-1)*a^p≤p*(1/2:ℝ)^(p-1)-(p-1)*(1/2:ℝ)^p at hmono
  rw [hhalf,hh2] at hmono
  have he : p*(2/(2:ℝ)^p)-(p-1)*(1/(2:ℝ)^p)=(p+1)/(2:ℝ)^p := by ring
  rw [he] at hmono
  have hh := half_bregman_bound p hp hp2
  rw [hpow] at hmono ⊢
  nlinarith

theorem relative_power_bregman (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (h : a ≤ b / 2) (hp : 1 < p) (hp2 : p ≤ 2) :
    (p-1)*b^p/16 ≤ b^p-a^p-p*a^(p-1)*(b-a) := by
  let t := a/b
  have ht : 0≤t := div_nonneg ha hb.le
  have ht2 : t≤1/2 := (div_le_iff₀ hb).mpr (by linarith)
  have hr := relative_power_unit t p ht ht2 hp hp2
  have hbne : b≠0 := hb.ne'
  have ha' : a=b*t := by dsimp [t]; field_simp
  have h1 : a^p=b^p*t^p := by rw [ha',Real.mul_rpow hb.le ht]
  have h2 : a^(p-1)=b^(p-1)*t^(p-1) := by rw [ha',Real.mul_rpow hb.le ht]
  have h3 : b^(p-1)*b=b^p := by rw [Real.rpow_sub_one hbne,div_mul_cancel₀ _ hbne]
  have h4 : b-a=b*(1-t) := by rw [ha']; ring
  have hh := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hb.le p)
  rw [h1,h2,h4]
  calc
    (p-1)*b^p/16 ≤ (1-t^p-p*t^(p-1)*(1-t))*b^p := by linarith
    _ = b^p-b^p*t^p-p*(b^(p-1)*t^(p-1))*(b*(1-t)) := by rw [←h3]; ring

theorem scalar_power_tangent (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    a^p+p*a^(p-1)*(b-a) ≤ b^p := by
  have hc := convexOn_rpow hp.le
  have hd := Real.hasDerivAt_rpow_const (x:=a) (p:=p) (Or.inr hp.le)
  rcases lt_trichotomy a b with hab | hab | hab
  · have hs := hc.le_slope_of_hasDerivAt (show a∈Ici (0:ℝ) from ha) (show b∈Ici (0:ℝ) from hb) hab
        hd
    rw [slope_def_field] at hs
    linarith [(le_div_iff₀ (sub_pos.mpr hab)).mp hs]
  · subst b
    ring_nf
    rfl
  · have hs := hc.slope_le_of_hasDerivAt (show b∈Ici (0:ℝ) from hb) (show a∈Ici (0:ℝ) from ha) hab
        hd
    rw [slope_def_field] at hs
    have hh := (div_le_iff₀ (sub_pos.mpr hab)).mp hs
    linarith

/-- The directional derivative `p * ‖z‖^(p-1) * (Re (z' * star z) / ‖z‖ - ‖z‖)` of `‖·‖^p` at `z`
towards `z'`. -/
noncomputable def radialGradient (p : ℝ) (z z' : ℂ) : ℝ :=
  p*‖z‖^(p-1)*(((z'*star z).re)/‖z‖-‖z‖)
/-- The Bregman divergence `‖z'‖^p - ‖z‖^p - radialGradient p z z'` of the function `‖·‖^p`. -/
noncomputable def radialBregman (p : ℝ) (z z' : ℂ) : ℝ :=
  ‖z'‖^p-‖z‖^p-radialGradient p z z'

theorem radial_gradient_bound (p : ℝ) (hp : 1 < p) (z z' : ℂ) :
    radialGradient p z z'≤p*‖z‖^(p-1)*(‖z'‖-‖z‖) := by
  unfold radialGradient
  have hnon : 0≤p*‖z‖^(p-1) := mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ hnon
  by_cases hz : ‖z‖=0
  · simp [hz, norm_nonneg]
  · have hn : 0<‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hh : (z'*star z).re≤‖z'‖*‖z‖ := by
      calc
        (z'*star z).re≤‖z'*star z‖ := Complex.re_le_norm _
        _=‖z'‖*‖z‖ := by rw [norm_mul,norm_star]
    have hh' := (div_le_iff₀ hn).mpr hh
    linarith

theorem radial_bregman_nonneg (p : ℝ) (hp : 1 < p) (z z' : ℂ) :
    0≤radialBregman p z z' := by
  unfold radialBregman
  linarith [radial_gradient_bound p hp z z',scalar_power_tangent ‖z‖ ‖z'‖ p
    (norm_nonneg _) (norm_nonneg _) hp]

theorem radial_bregman_relative (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (z z' : ℂ)
    (h : ‖z‖ ≤ ‖z'‖ / 2) (hpos : 0 < ‖z'‖) :
    (p-1)*‖z'‖^p/16 ≤ radialBregman p z z' := by
  unfold radialBregman
  linarith [radial_gradient_bound p hp z z',relative_power_bregman ‖z‖ ‖z'‖ p
    (norm_nonneg _) hpos h hp hp2]

open Finset BigOperators

theorem radial_gradient_barycenter {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (z : ℂ) (Z : ι → ℂ) (hW : ∑ i ∈ S, w i = 1)
    (hZ : ∑ i ∈ S, (w i : ℂ) * Z i = z) (p : ℝ) :
    ∑ i∈S,w i*radialGradient p z (Z i)=0 := by
  classical
  have hproj : ∑ i∈S,w i*(Z i*star z).re=‖z‖^2 := by
    have h := congrArg (fun u:ℂ=>(u*star z).re) hZ
    rw [Finset.sum_mul,Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at h
    simpa only [Complex.star_def,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero] using h
  have hratio : (‖z‖^2)/‖z‖=‖z‖ := by
    by_cases hz : ‖z‖=0
    · simp [hz]
    · field_simp
  unfold radialGradient
  calc
    (∑ i∈S,w i*(p*‖z‖^(p-1)*((Z i*star z).re/‖z‖-‖z‖))) =
        p*‖z‖^(p-1)*(∑ i∈S,((w i*(Z i*star z).re)/‖z‖-w i*‖z‖)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=0 := by rw [Finset.sum_sub_distrib,←Finset.sum_div,hproj,hratio,←Finset.sum_mul,hW,one_mul,
        sub_self,mul_zero]

theorem radial_bregman_barycenter {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (z : ℂ) (Z : ι → ℂ) (hW : ∑ i ∈ S, w i = 1)
    (hZ : ∑ i ∈ S, (w i : ℂ) * Z i = z) (p : ℝ) :
    (∑ i∈S,w i*radialBregman p z (Z i))=(∑ i∈S,w i*‖Z i‖^p)-‖z‖^p := by
  unfold radialBregman
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hW,one_mul,
    radial_gradient_barycenter S w z Z hW hZ p,sub_zero]

theorem relative_power_mean_gain {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (z : ℂ) (Z : ι → ℂ) (hW : ∑ i ∈ S, w i = 1)
    (hZ : ∑ i ∈ S, (w i : ℂ) * Z i = z) (hw : ∀ i ∈ S, 0 ≤ w i)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    (∑ i∈S,w i*(if ‖z‖≤‖Z i‖/2 ∧ 0<‖Z i‖ then (p-1)*‖Z i‖^p/16 else 0)) ≤
      (∑ i∈S,w i*‖Z i‖^p)-‖z‖^p := by
  rw [←radial_bregman_barycenter S w z Z hW hZ p]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  by_cases h : ‖z‖≤‖Z i‖/2 ∧ 0<‖Z i‖
  · simp only [h]
    exact radial_bregman_relative p hp hp2 z (Z i) h.1 h.2
  · simp only [h]
    exact radial_bregman_nonneg p hp z (Z i)

theorem macro_power_exponent (M : ℝ) (hM : 1 ≤ M) :
    1<1+1/Real.log (4*M) ∧ 1+1/Real.log (4*M)≤2 := by
  have h4 : 1<Real.log (4*M) := by
    have hlog : Real.log 4≤Real.log (4*M) := Real.log_le_log (by norm_num) (by linarith)
    have hlog4 : Real.log 4=2*Real.log 2 := by
      rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith [Real.log_two_gt_d9]
  constructor
  · have hp : 0<1/Real.log (4*M) := div_pos (by norm_num) (by linarith)
    linarith
  · have hp : 1/Real.log (4*M)≤1 := (div_le_one (by linarith)).mpr h4.le
    linarith

theorem macro_tail_rpow (M b : ℝ) (hM : 1 ≤ M)
    (hb : (1 / 100000 : ℝ) / M ^ 2 ≤ b) :
    Real.exp (-12)≤b^(1/Real.log (4*M)) := by
  have hM0 : 0<M := by linarith
  have hε : 0<(1/100000:ℝ)/M^2 := by positivity
  have hb0 : 0<b := hε.trans_le hb
  have hlogM : 0≤Real.log M := Real.log_nonneg hM
  have hlog4M : 0<Real.log (4*M) := Real.log_pos (by linarith)
  have hlogb : Real.log ((1/100000:ℝ)/M^2)≤Real.log b := Real.log_le_log hε hb
  have hlog100000 : Real.log (100000:ℝ)≤12*Real.log 4 := by
    have hh : Real.log (100000:ℝ)≤Real.log ((4:ℝ)^12) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  rw [Real.log_div (by norm_num) (by positivity : M^2≠0),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at hlogb
  have hlog4 : Real.log (4*M)=Real.log 4+Real.log M :=
    Real.log_mul (by norm_num) hM0.ne'
  have hlo : -12*Real.log (4*M)≤Real.log b := by
    rw [hlog4]
    norm_num at hlogb
    linarith
  rw [Real.rpow_def_of_pos hb0,Real.exp_le_exp]
  calc
    (-12:ℝ)≤Real.log b/Real.log (4*M) := (le_div_iff₀ hlog4M).mpr hlo
    _=Real.log b*(1/Real.log (4*M)) := by ring

theorem macro_relative_gain_scalar (M b : ℝ) (hM : 1 ≤ M)
    (hb : (1 / 100000 : ℝ) / M ^ 2 ≤ b) :
    Real.exp (-12)*b/(32*Real.log (2*M)) ≤
      ((1+1/Real.log (4*M))-1)*b^(1+1/Real.log (4*M))/16 := by
  have hb0 : 0<b := (by positivity : 0<(1/100000:ℝ)/M^2).trans_le hb
  have hlog2M : 0<Real.log (2*M) := Real.log_pos (by linarith)
  have hlog4M : 0<Real.log (4*M) := Real.log_pos (by linarith)
  have hlogcmp : Real.log (4*M)≤2*Real.log (2*M) := by
    have hm : 4*M≤(2*M)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤M by linarith)]
    have hh := Real.log_le_log (by positivity : 0<4*M) hm
    rwa [Real.log_pow] at hh
  have htail := macro_tail_rpow M b hM hb
  have hpower : Real.exp (-12)*b≤b^(1+1/Real.log (4*M)) := by
    rw [Real.rpow_add hb0,Real.rpow_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left htail hb0.le
  have hdiv : 0<32*Real.log (2*M) := by positivity
  have hdiv' : 0<16*Real.log (4*M) := by positivity
  have hle : 16*Real.log (4*M)≤32*Real.log (2*M) := by linarith
  calc
    Real.exp (-12)*b/(32*Real.log (2*M)) ≤
        Real.exp (-12)*b/(16*Real.log (4*M)) :=
      div_le_div_of_nonneg_left (by positivity) hdiv' hle
    _≤b^(1+1/Real.log (4*M))/(16*Real.log (4*M)) :=
      div_le_div_of_nonneg_right hpower hdiv'.le
    _=((1+1/Real.log (4*M))-1)*b^(1+1/Real.log (4*M))/16 := by
      field_simp
      ring

end FourierEntropyScalar

end FourierBank
