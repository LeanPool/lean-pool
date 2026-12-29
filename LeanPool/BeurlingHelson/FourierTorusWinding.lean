/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusM8
public import LeanPool.BeurlingHelson.FourierIntegerPowers

/-! # Winding and Wiener norm on the torus -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTorusWinding
open MeasureTheory UnitAddTorus FourierHitCover FourierGlobalDefect FourierDiagonalInduction
open FourierMeasureTransfer FourierTorusLine FourierTorusM8 FourierM8Exponent
    FourierCircleCoefficients FourierIntegerPowers
open scoped BigOperators ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : Type*} [Fintype d]

theorem phaseExp_line_add (a b : ℝ) : phaseExp (a+b)=phaseExp a*phaseExp b := by
  unfold phaseExp
  push_cast
  rw [add_mul,Complex.exp_add]

omit [Fintype d] in
theorem affine_line_translation (f : C(UnitAddTorus d, ℂ)) (v : d → ℝ)
    (hd : DenseRange (line v)) (a b : ℝ)
    (hf : ∀ t, f (line v t) = phaseExp (a * t + b)) :
    ∀ x t,f (x+line v t)=phaseExp (a*t)*f x := by
  intro x t
  have hc : IsClosed {x : UnitAddTorus d | f (x+line v t)=phaseExp (a*t)*f x} :=
    isClosed_eq (f.continuous.comp (continuous_id.add continuous_const))
        (continuous_const.mul f.continuous)
  have hs : Set.range (line v)⊆{x : UnitAddTorus d | f (x+line v t)=phaseExp (a*t)*f x} := by
    rintro _ ⟨s,rfl⟩
    change f (line v s+line v t)=phaseExp (a*t)*f (line v s)
    rw [←line_add,hf,hf,←phaseExp_line_add]
    congr 1
    ring
  have hh := closure_minimal hs hc
  rw [hd.closure_range] at hh
  exact hh (Set.mem_univ x)

theorem affine_line_coeff_frequency (f : C(UnitAddTorus d, ℂ)) (v : d → ℝ)
    (a : ℝ) (hinv : ∀ x t, f (x + line v t) = phaseExp (a * t) * f x)
    (n : d → ℤ) (hn : mFourierCoeff f n ≠ 0) :
    a=2*Real.pi*frequency v n := by
  by_contra hne
  let c : ℝ := a-2*Real.pi*frequency v n
  have hc : c≠0 := sub_ne_zero.mpr hne
  let t : ℝ := Real.pi/c
  have hct : c*t=Real.pi := by unfold t; field_simp
  have hh := integral_add_right_eq_self (μ:=(volume : Measure (UnitAddTorus d)))
    (fun x : UnitAddTorus d=>mFourier (-n) x • f x) (line v t)
  have hfreq : frequency v (-n)=-frequency v n := by
    simp [frequency,Finset.sum_neg_distrib]
  have hphase : mFourier (-n) (line v t)*phaseExp (a*t) = -1 := by
    rw [line_fourier,hfreq,←phaseExp_line_add]
    have he : 2*Real.pi*t*(-frequency v n)+a*t=c*t := by unfold c;ring
    rw [he,hct]
    exact Complex.exp_pi_mul_I
  have he : (fun x : UnitAddTorus d=>mFourier (-n) (x+line v t) • f (x+line v t)) =
      fun x=> - (mFourier (-n) x • f x) := by
    funext x
    have hmul : mFourier (-n) (x+line v t)=mFourier (-n) x*mFourier (-n) (line v t) := by
      unfold mFourier
      simp only [ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,
          Circle.coe_mul,←Finset.prod_mul_distrib]
    rw [hmul,hinv]
    simp only [smul_eq_mul]
    calc
      _ = (mFourier (-n) (line v t)*phaseExp (a*t))*(mFourier (-n) x*f x) := by ring
      _ = _ := by rw [hphase];ring
  rw [he,integral_neg] at hh
  exact hn (neg_eq_self.mp hh)

theorem affine_line_scalar_character (f : C(UnitAddTorus d, ℂ)) (v : d → ℝ)
    (hv : IndependentDirection v) (a b : ℝ)
    (hf : ∀ t, f (line v t) = phaseExp (a * t + b)) :
    ∃ (c : ℂ) (n : d→ℤ), ‖c‖=1 ∧ ∀ x,f x=c*mFourier n x := by
  classical
  have hd := denseRange_line v hv
  have htrans := affine_line_translation f v hd a b hf
  have hnz : ∃ n,mFourierCoeff f n≠0 := by
    by_contra! h
    have he : mFourierCoeff f=(fun _ : d→ℤ=>0) := funext h
    have hsum : Summable (mFourierCoeff f) := by rw [he];exact summable_zero
    have hh := (hasSum_mFourier_series_apply_of_summable (f:=f) hsum (line v 0)).tsum_eq.symm
    simp only [h,zero_smul,tsum_zero,hf,mul_zero,zero_add] at hh
    exact (Complex.exp_ne_zero _ ) hh
  obtain ⟨n,hn⟩:=hnz
  have ha := affine_line_coeff_frequency f v a htrans n hn
  have hzero (m : d→ℤ) (hm : m≠n) : mFourierCoeff f m=0 := by
    by_contra hne
    have hb := affine_line_coeff_frequency f v a htrans m hne
    apply hm
    apply independent_frequency_injective v hv
    exact mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) (hb.symm.trans ha)
  have hsum : Summable (mFourierCoeff f) :=
    summable_of_ne_finset_zero (s:={n}) (fun m hm=>hzero m (by simpa using hm))
  have hchar (x:UnitAddTorus d) : f x=mFourierCoeff f n*mFourier n x := by
    have hh := (hasSum_mFourier_series_apply_of_summable (f:=f) hsum x).tsum_eq.symm
    rw [tsum_eq_single n] at hh
    · simpa [smul_eq_mul] using hh
    · intro m hm
      simp [hzero m hm]
  refine ⟨mFourierCoeff f n,n,?_,hchar⟩
  have he := hchar (line v 0)
  rw [line_fourier,hf] at he
  simp only [mul_zero,zero_mul,zero_add] at he
  unfold phaseExp at he
  have hn := congrArg norm he
  simpa [Complex.norm_exp_ofReal_mul_I] using hn.symm

/-- Exact positive-power lower bound for every continuous unitary finite-torus
function not a scalar Haar character, including arbitrary winding. -/
theorem finite_torus_all_winding (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (c : ℂ) (n : Fin r→ℤ), ‖c‖=1 ∧ ∀ x,f x=c*mFourier n x) :
    ∃ D>0,∀ n : ℕ, Summable (fun k=>‖mFourierCoeff (f^n) k‖) →
      Real.exp 1≤Real.log (2+(n:ℝ)*D) →
      Real.log (2+(n:ℝ)*D)/(4*realLineConstant*(Real.log (Real.log (2+(n:ℝ)*D)))^2)≤
        (∑' k,‖mFourierCoeff (f^n) k‖)^8 := by
  let v := finiteDirection r
  let g : ℝ→ℂ := fun t=>f (line v t)
  have hg : UniformContinuous g := (CompactSpace.uniformContinuous_of_continuous f.continuous).comp
      (line_uniformContinuous v)
  obtain ⟨p,hp,hlift⟩ := normalized_uniform_lift_exists g hg (3/4) (by norm_num)
      (fun t=>by rw [show g t=f (line v t) from rfl,hunit];norm_num)
  have hphase (x : ℝ) : phaseExp (p x)=f (line v x) := by
    rw [hlift]
    change f (line v x)/(‖f (line v x)‖:ℂ)=_
    rw [hunit,Complex.ofReal_one,div_one]
  have hn : ¬∃ a b : ℝ,∀ t,p t=a*t+b := by
    rintro ⟨a,b,hab⟩
    apply hna
    exact affine_line_scalar_character f v (finiteDirection_independent r) a b
      (fun t=>by rw [←hab, hphase])
  obtain ⟨t,ht⟩ := nonaffine_positive_defect p hp hn
  refine ⟨phaseDefect p t,ht,?_⟩
  intro n hs hLarge
  let c : (Fin r→ℤ)→ℂ := mFourierCoeff (f^n)
  let F : (Fin r→ℤ)→ℝ := fun k=>2*Real.pi*frequency v k
  have hF : Function.Injective F := by
    intro k l he
    apply independent_frequency_injective v (finiteDirection_independent r)
    exact mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) he
  have H : ∀ x,phaseExp ((n:ℝ)*p x)=∑' k,c k*χ x (F k) := by
    intro x
    rw [phaseExp_nsmul,hphase,←ContinuousMap.pow_apply]
    exact torus_series_identity (f^n) v hs x
  have he := real_frequency_bound c F hF hs _ (uniform_scaled p hp (n:ℝ)) H t
  rw [defect_scale p hp,abs_of_nonneg (Nat.cast_nonneg n)] at he
  have hM : 1≤∑' k,‖c k‖ := by
    have hnorm : ∀ k, ‖c k*χ 0 (F k)‖=‖c k‖ := by intro k; rw [norm_mul,χ_norm,mul_one]
    have hh := norm_tsum_le_tsum_norm (show Summable (fun k=>‖c k*χ 0 (F k)‖) by
        simpa only [hnorm,c,ContinuousMap.coe_pow] using hs)
    rw [←H 0] at hh
    unfold phaseExp at hh
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_self,Real.exp_zero,hnorm] at hh
    exact hh
  exact invert_m8 _ _ _ hM realLineConstant_ge_one hLarge he

/-- The pointwise integer power `f^n` of a unimodular continuous function on the torus. -/
def torusIntPower (f : C(UnitAddTorus d, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (n : ℤ) : C(UnitAddTorus d,ℂ) :=
  ⟨fun x=>f x^n, f.continuous.zpow₀ n (fun x=>Or.inl (by
    intro h
    have hh := hu x
    simp [h] at hh))⟩

omit [Fintype d] in
theorem torusIntPower_apply (f : C(UnitAddTorus d, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (n : ℤ)
    (x : UnitAddTorus d) :
    torusIntPower f hu n x=f x^n := rfl

/-- The sum of the norms of the Fourier coefficients of `f` in `ℝ≥0∞`, equal to `⊤` if not summable.
-/
def torusWienerNorm (f : C(UnitAddTorus d, ℂ)) : ℝ≥0∞ := by
  classical
  exact
  if Summable (fun k=>‖mFourierCoeff f k‖) then ENNReal.ofReal (∑' k,‖mFourierCoeff f k‖) else ⊤

theorem finite_torus_all_integer_powers (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (c : ℂ) (n : Fin r→ℤ), ‖c‖=1 ∧ ∀ x,f x=c*mFourier n x) :
    ∃ D>0,∀ n : ℤ, Summable (fun k=>‖mFourierCoeff (torusIntPower f hunit n) k‖) →
      Real.exp 1≤Real.log (2+|(n:ℝ)| * D) →
      Real.log (2+|(n:ℝ)| * D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| * D)))^2)≤
        (∑' k,‖mFourierCoeff (torusIntPower f hunit n) k‖)^8 := by
  let v := finiteDirection r
  let g : ℝ→ℂ := fun t=>f (line v t)
  have hg : UniformContinuous g := (CompactSpace.uniformContinuous_of_continuous f.continuous).comp
      (line_uniformContinuous v)
  obtain ⟨p,hp,hlift⟩ := normalized_uniform_lift_exists g hg (3/4) (by norm_num)
      (fun t=>by rw [show g t=f (line v t) from rfl,hunit];norm_num)
  have hphase (x : ℝ) : phaseExp (p x)=f (line v x) := by
    rw [hlift]
    change f (line v x)/(‖f (line v x)‖:ℂ)=_
    rw [hunit,Complex.ofReal_one,div_one]
  have hn : ¬∃ a b : ℝ,∀ t,p t=a*t+b := by
    rintro ⟨a,b,hab⟩
    apply hna
    exact affine_line_scalar_character f v (finiteDirection_independent r) a b
      (fun t=>by rw [←hab, hphase])
  obtain ⟨t,ht⟩ := nonaffine_positive_defect p hp hn
  refine ⟨phaseDefect p t,ht,?_⟩
  intro n hs hLarge
  let c : (Fin r→ℤ)→ℂ := mFourierCoeff (torusIntPower f hunit n)
  let F : (Fin r→ℤ)→ℝ := fun k=>2*Real.pi*frequency v k
  have hF : Function.Injective F := by
    intro k l he
    apply independent_frequency_injective v (finiteDirection_independent r)
    exact mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) he
  have H : ∀ x,phaseExp ((n:ℝ)*p x)=∑' k,c k*χ x (F k) := by
    intro x
    rw [phaseExp_zsmul,hphase,←torusIntPower_apply f hunit n]
    exact torus_series_identity (torusIntPower f hunit n) v hs x
  have he := real_frequency_bound c F hF hs _ (uniform_scaled p hp (n:ℝ)) H t
  rw [defect_scale p hp] at he
  have hM : 1≤∑' k,‖c k‖ := by
    have hnorm : ∀ k, ‖c k*χ 0 (F k)‖=‖c k‖ := by intro k; rw [norm_mul,χ_norm,mul_one]
    have hh := norm_tsum_le_tsum_norm (show Summable (fun k=>‖c k*χ 0 (F k)‖) by
        simpa only [hnorm,c] using hs)
    rw [←H 0] at hh
    unfold phaseExp at hh
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_self,Real.exp_zero,hnorm] at hh
    exact hh
  exact invert_m8 _ _ _ hM realLineConstant_ge_one hLarge he

theorem finite_torus_exact_every_integer_power (r : ℕ) (f : C(UnitAddTorus (Fin r), ℂ))
    (hunit : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (c : ℂ) (n : Fin r→ℤ), ‖c‖=1 ∧ ∀ x,f x=c*mFourier n x) :
    ∃ D>0,∀ n : ℤ, Real.exp 1≤Real.log (2+|(n:ℝ)| * D) →
      ENNReal.ofReal
          (Real.log (2+|(n:ℝ)| * D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| * D)))^2))≤
        torusWienerNorm (torusIntPower f hunit n)^8 := by
  classical
  obtain ⟨D,hD,H⟩ := finite_torus_all_integer_powers r f hunit hna
  refine ⟨D,hD,?_⟩
  intro n hL
  by_cases hs : Summable (fun k=>‖mFourierCoeff (torusIntPower f hunit n) k‖)
  · simp only [torusWienerNorm,hs,ite_true]
    rw [←ENNReal.ofReal_pow (tsum_nonneg (fun _=>norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (H n hs hL)
  · simp [torusWienerNorm,hs]

end FourierTorusWinding

end
end FourierBank
