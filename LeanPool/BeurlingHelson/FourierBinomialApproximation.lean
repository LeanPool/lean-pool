/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierNearUnitExpansion
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Binomial and Chebyshev approximation of fractional powers -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierBinomialApproximation
open scoped BigOperators
open Complex Filter

theorem real_choose_step (a : ℝ) (n : ℕ) :
    Ring.choose a (n+1)=Ring.choose a n*(a-n)/(n+1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, smul_eq_mul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
  have hn : (n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n+1:ℝ)≠0:=by positivity
  field_simp
  ring

theorem real_choose_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |Ring.choose a n|≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [real_choose_step,abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤(n+1:ℝ))]
    have hab : |a-n|≤(n+1:ℝ):=abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
    exact (div_le_one (by positivity : 0<(n+1:ℝ))).mpr
      ((mul_le_mul ih hab (abs_nonneg _) (by norm_num : 0≤(1:ℝ))).trans_eq (one_mul _))

theorem complex_binomial_hasSum (a : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n=>((Ring.choose a n:ℝ):ℂ)*z^n) ((1+z)^(a:ℂ)) := by
  have h := (@Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a:ℂ)).hasSum_sub
    (y:=z) (by
      rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
      simpa [Metric.mem_ball,dist_zero_right] using hz)
  simpa [binomialSeries,FormalMultilinearSeries.coeff_ofScalars,Complex.ofReal_choose,mul_comm]
      using h

/-- The sum of the first `n` terms `choose a k * z^k` of the binomial series. -/
def partialBinomial (a : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k∈Finset.range n,((Ring.choose a k:ℝ):ℂ)*z^k

theorem partial_binomial_error (a ρ : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) (hz : ‖z‖ ≤ ρ) (n : ℕ) :
    ‖(1+z)^(a:ℂ)-partialBinomial a z n‖≤ρ^n/(1-ρ) := by
  let f : ℕ→ℂ:=fun k=>((Ring.choose a k:ℝ):ℂ)*z^k
  have hsum:=complex_binomial_hasSum a z (hz.trans_lt hρ1)
  have hb (k : ℕ) : ‖f k‖≤ρ^k:=by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact (mul_le_mul (real_choose_bound a ha ha1 k) (pow_le_pow_left₀ (norm_nonneg _) hz k)
        (by positivity) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
  have hgeo : Summable (fun k : ℕ=>ρ^k):=summable_geometric_of_lt_one hρ hρ1
  have hTail : Summable (fun k=>‖f (k+n)‖):=
    Summable.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>by rw [←pow_add];exact hb (k+n))
      (hgeo.mul_right (ρ^n))
  have hTailEq : (∑' k,ρ^k*ρ^n)=ρ^n/(1-ρ):=by
    rw [tsum_mul_right,tsum_geometric_of_lt_one hρ hρ1]
    ring
  have hdecomp : (∑ k∈Finset.range n,f k)+(∑' k,f (k+n))=(1+z)^(a:ℂ):=by
    rw [hsum.summable.sum_add_tsum_nat_add n,hsum.tsum_eq]
  have he : (1+z)^(a:ℂ)-partialBinomial a z n=∑' k,f (k+n):=by
    rw [←hdecomp]
    unfold partialBinomial
    change (∑ k∈Finset.range n,f k)+(∑' k,f (k+n))-(∑ k∈Finset.range n,f k)=_
    ring
  rw [he,←hTailEq]
  exact (norm_tsum_le_tsum_norm hTail).trans
    (hTail.tsum_le_tsum (fun k=>by rw [←pow_add];exact hb _) (hgeo.mul_right _))

/-- The ratio `(√(1+δ) - √δ) / (√(1+δ) + √δ)`. -/
def rho (δ : ℝ) : ℝ :=
  (Real.sqrt (1+δ)-Real.sqrt δ)/(Real.sqrt (1+δ)+Real.sqrt δ)

theorem rho_bounds (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0≤rho δ ∧ rho δ<1 ∧ Real.sqrt δ/2≤1-rho δ := by
  let a:=Real.sqrt (1+δ)
  let b:=Real.sqrt δ
  have ha : 0<a:=Real.sqrt_pos.2 (by linarith)
  have hb : 0<b:=Real.sqrt_pos.2 hδ
  have ha2 : a^2=1+δ:=Real.sq_sqrt (by linarith)
  have hb2 : b^2=δ:=Real.sq_sqrt hδ.le
  have hab : b<a:=by nlinarith [sq_nonneg (a-b)]
  have hsum : 0<a+b:=by positivity
  have hab4 : a+b≤4:=by
    have ha' : a≤2:=by nlinarith
    have hb' : b≤1:=by nlinarith
    linarith
  change 0≤(a-b)/(a+b) ∧ (a-b)/(a+b)<1 ∧ b/2≤1-(a-b)/(a+b)
  refine ⟨div_nonneg (sub_nonneg.mpr hab.le) hsum.le,(div_lt_one hsum).mpr (by linarith),?_⟩
  have he : 1-(a-b)/(a+b)=2*b/(a+b):=by field_simp;ring
  rw [he,le_div_iff₀ hsum]
  nlinarith [mul_le_mul_of_nonneg_left hab4 hb.le]

/-- The unit complex number `exp (i * arccos (2x - 1))`. -/
def unitArc (x : ℝ) : ℂ := Complex.exp ((Real.arccos (2*x-1):ℂ)*Complex.I)

theorem unitArc_norm (x : ℝ) : ‖unitArc x‖=1 := by
  unfold unitArc
  rw [Complex.norm_exp]
  simp

theorem unitArc_re (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : (unitArc x).re=2*x-1 := by
  unfold unitArc
  rw [Complex.exp_ofReal_mul_I_re,Real.cos_arccos (by linarith) (by linarith)]

theorem rho_factor (δ x : ℝ) (hδ : 0 < δ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(1+(rho δ:ℂ)*unitArc x)/((1+rho δ:ℝ):ℂ)‖^2=(δ+x)/(1+δ) := by
  let a:=Real.sqrt (1+δ)
  let b:=Real.sqrt δ
  have ha : 0<a:=Real.sqrt_pos.2 (by linarith)
  have hb : 0<b:=Real.sqrt_pos.2 hδ
  have ha2 : a^2=1+δ:=Real.sq_sqrt (by linarith)
  have hb2 : b^2=δ:=Real.sq_sqrt hδ.le
  have hab : b<a:=by nlinarith [sq_nonneg (a-b)]
  have hsum : 0<a+b:=by positivity
  let z:=unitArc x
  have hz : ‖z‖=1:=unitArc_norm x
  have hzre : z.re=2*x-1:=unitArc_re x hx hx1
  have hzsq : z.re^2+z.im^2=1:=by
    have h : Complex.normSq z=1:=by rw [Complex.normSq_eq_norm_sq,hz,one_pow]
    simpa [Complex.normSq_apply,pow_two] using h
  have hR : 0≤rho δ:=div_nonneg (sub_nonneg.mpr hab.le) hsum.le
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hZ : ‖1+(rho δ:ℂ)*z‖^2=(1-rho δ)^2+4*rho δ*x:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,
      Complex.add_im,Complex.one_im,Complex.mul_im,zero_mul,zero_add,add_zero]
    rw [hzre] at *
    nlinarith [hzsq]
  rw [hZ]
  change ((1-(a-b)/(a+b))^2+4*((a-b)/(a+b))*x)/(1+(a-b)/(a+b))^2=(δ+x)/(1+δ)
  have haB : a+b≠0:=hsum.ne'
  have ha1 : 1+δ≠0:=by linarith
  field_simp
  have hnum : (a+b-(a-b))^2+(a-b)*(a+b)*4*x=4*(δ+x):=by
    nlinarith [congrArg (fun y : ℝ=>y*x) ha2,congrArg (fun y : ℝ=>y*x) hb2]
  have hden : (a+b+(a-b))^2=4*(1+δ):=by nlinarith
  rw [hnum,hden]
  ring

open Polynomial.Chebyshev

/-- The `k`-th binomial coefficient of exponent `a` multiplied by `ρ^k`. -/
def coeff (a ρ : ℝ) (k : ℕ) : ℝ:=Ring.choose a k*ρ^k

/-- The Chebyshev polynomial approximation in `2x - 1` built from the first `n` binomial
coefficients, normalized by `((1+ρ)^a)^2`. -/
def chebApprox (a ρ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i∈Finset.range n,∑ j∈Finset.range n,
    coeff a ρ i*coeff a ρ j*(T ℝ ((i:ℤ)-(j:ℤ))).eval (2*x-1))/((1+ρ)^a)^2

theorem power_arc_re (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (i j : ℕ) :
    (unitArc x^i*(starRingEnd ℂ) (unitArc x^j)).re=(T ℝ ((i:ℤ)-(j:ℤ))).eval (2*x-1) := by
  let t:=Real.arccos (2*x-1)
  have hcos : Real.cos t=2*x-1:=Real.cos_arccos (by linarith) (by linarith)
  rw [←hcos,T_real_cos]
  unfold unitArc
  change (Complex.exp ((t:ℂ)*Complex.I)^i*(starRingEnd ℂ) (Complex.exp ((t:ℂ)*Complex.I)^j)).re=_
  rw [←Complex.exp_natCast_mul,←Complex.exp_natCast_mul,←Complex.exp_conj,←Complex.exp_add]
  have he : ((i:ℂ)*((t:ℂ)*Complex.I))+(starRingEnd ℂ) ((j:ℂ)*((t:ℂ)*Complex.I))=
      (((((i:ℤ)-(j:ℤ)):ℝ)*t:ℝ):ℂ)*Complex.I:=by
    simp only [map_mul,Complex.conj_natCast,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

theorem chebApprox_eq_norm (a ρ : ℝ) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hρ : 0 ≤ ρ) :
    chebApprox a ρ n x=‖partialBinomial a ((ρ:ℂ)*unitArc x) n/(((1+ρ)^a:ℝ):ℂ)‖^2 := by
  let z:=unitArc x
  let b:=coeff a ρ
  let f : ℂ:=∑ i∈Finset.range n,(b i:ℂ)*z^i
  have hF : partialBinomial a ((ρ:ℂ)*z) n=f:=by
    unfold partialBinomial f b coeff
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [mul_pow]
    ring
  have hnorm : ‖f‖^2=∑ i∈Finset.range n,∑ j∈Finset.range n,
      b i*b j*(T ℝ ((i:ℤ)-(j:ℤ))).eval (2*x-1):=by
    rw [←Complex.normSq_eq_norm_sq]
    have he : (f*(starRingEnd ℂ) f).re=Complex.normSq f:=by rw [Complex.mul_conj,Complex.ofReal_re]
    rw [←he]
    unfold f
    simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hh : (b i:ℂ)*z^i*((b j:ℂ)*(starRingEnd ℂ) (z^j))=
        ((b i*b j:ℝ):ℂ)*(z^i*(starRingEnd ℂ) (z^j)):=by push_cast;ring
    rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,power_arc_re x hx
        hx1 i j]
  unfold chebApprox
  rw [hF,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),hnorm]

theorem normalized_cpow_identity (a δ x : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(1+(rho δ:ℂ)*unitArc x)^(a:ℂ)/(((1+rho δ)^a:ℝ):ℂ)‖^2=((δ+x)/(1+δ))^a := by
  have hρ:=rho_bounds δ hδ hδ1
  have hpos : 0<1+rho δ:=by linarith [hρ.1]
  have hNorm : ‖(1+(rho δ:ℂ)*unitArc x)^(a:ℂ)/(((1+rho δ)^a:ℝ):ℂ)‖=
      ‖(1+(rho δ:ℂ)*unitArc x)/((1+rho δ:ℝ):ℂ)‖^a:=by
    rw [norm_div,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg
          (Real.rpow_nonneg hpos.le _),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
              hpos.le,
      Real.div_rpow (norm_nonneg _) hpos.le]
  have hpow (y : ℝ) (hy : 0≤y) : (y^a)^2=(y^2)^a:=by
    calc
      _=(y^a)^(2:ℝ):=by norm_num
      _=y^(a*2):=(Real.rpow_mul hy _ _).symm
      _=y^(2*a):=by rw [mul_comm a 2]
      _=(y^2)^a:=by rw [Real.rpow_mul hy];norm_num
  rw [hNorm,hpow _ (norm_nonneg _),rho_factor δ x hδ hx hx1]

theorem chebApprox_error (a δ : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTail : rho δ ^ n / (1 - rho δ) ≤ 1) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |chebApprox a (rho δ) n x-((δ+x)/(1+δ))^a|≤3*(rho δ^n/(1-rho δ)) := by
  let r:=rho δ
  let E:=r^n/(1-r)
  let u:=(1+(r:ℂ)*unitArc x)^(a:ℂ)/(((1+r)^a:ℝ):ℂ)
  let v:=partialBinomial a ((r:ℂ)*unitArc x) n/(((1+r)^a:ℝ):ℂ)
  have hr:=rho_bounds δ hδ hδ1
  have hE : 0≤E:=div_nonneg (pow_nonneg hr.1 _) (sub_nonneg.mpr hr.2.1.le)
  have hden : 1≤(1+r)^a:=Real.one_le_rpow (by linarith [hr.1]) ha
  have hz : ‖(r:ℂ)*unitArc x‖≤r:=by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,unitArc_norm,r]
  have hErr : ‖u-v‖≤E:=by
    unfold u v
    rw [←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    apply (div_le_iff₀ (by linarith)).2
    exact (partial_binomial_error a r ha ha1 hr.1 hr.2.1 ((r:ℂ)*unitArc x) hz n).trans
      (by simpa using mul_le_mul_of_nonneg_left hden hE)
  have hu : ‖u‖≤1:=by
    have h1 : ‖u‖^2=((δ+x)/(1+δ))^a:=normalized_cpow_identity a δ x hδ hδ1 hx hx1
    have h2 : ((δ+x)/(1+δ))^a≤1:=Real.rpow_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)) ha
    nlinarith [norm_nonneg u]
  have hv : ‖v‖≤1+E:=by
    have h := (norm_sub_norm_le v u).trans (by simpa [norm_sub_rev] using hErr)
    linarith
  have hnorm : |‖v‖-‖u‖|≤E:=(abs_norm_sub_norm_le v u).trans (by simpa [norm_sub_rev] using hErr)
  rw [chebApprox_eq_norm a r n x hx hx1 hr.1,←normalized_cpow_identity a δ x hδ hδ1 hx hx1]
  change |‖v‖^2-‖u‖^2|≤3*E
  rw [show ‖v‖^2-‖u‖^2=(‖v‖-‖u‖)*(‖v‖+‖u‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hE1 : E≤1:=hTail
  have hMul:=mul_le_mul hnorm (show ‖v‖+‖u‖≤3 by linarith)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hE
  simpa [mul_comm] using hMul


end FourierBinomialApproximation

end
end FourierBank
