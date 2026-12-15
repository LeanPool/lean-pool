/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Inference.PosteriorVariance
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tilted posterior row laws at a varying local bias. -/

@[expose] public section
namespace C183LocalBias
open C183Inference C183Posterior C183Dipole C183Gradient C183X
open MeasureTheory ProbabilityTheory Filter Finset unitInterval
noncomputable section

open scoped Classical Topology NNReal in
/-- The scalar variable tested by the original posterior: the exact row
coefficient times the measured experiment's literal row spin sum. -/
def actualTiltedRowLaw (p : I) (L : ℕ) [NeZero L] : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨iid p (Site L),inferInstance⟩ : ProbabilityMeasure (Word L))
    (fun a => halfLogOdds p * S (0 : ZMod L) a)

open scoped Classical Topology NNReal in
/-- The characteristic function of one Bernoulli spin with mean `meanSign p`. -/
def singlePhase (p : I) (x : ℝ) : ℂ :=
  (Real.cos x : ℂ) + ((meanSign p * Real.sin x : ℝ) : ℂ) * Complex.I

open scoped Classical Topology NNReal in
private theorem single_spin_char (p : I) (z u : ℝ) :
    charFun ((bernoulliMeasure true false p).map (fun b => z*spin b)) u =
      singlePhase p (u*z) := by
  rw [charFun_apply_real, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    integral_bernoulliMeasure]
  simp only [Complex.real_smul,Complex.ofReal_mul,show spin true=(1:ℝ) by simp [spin],
    show spin false=(-1:ℝ) by simp [spin],Complex.ofReal_one,Complex.ofReal_neg]
  change (p:ℂ)*Complex.exp ((u:ℂ)*((z:ℂ)*1)*Complex.I) +
    ((1-(p:ℝ):ℝ):ℂ)*Complex.exp ((u:ℂ)*((z:ℂ)*(-1))*Complex.I) = _
  have a : (u:ℂ)*((z:ℂ)*1)=((u*z:ℝ):ℂ) := by push_cast;ring
  have b : (u:ℂ)*((z:ℂ)*(-1))=((- (u*z):ℝ):ℂ) := by push_cast;ring
  rw [a,b,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  unfold singlePhase meanSign
  push_cast
  ring

open scoped Classical Topology NNReal in
/-- Exact characteristic function before either the size limit or the
weak-bias limit. This is taken under the native product law on the torus. -/
theorem actual_tilted_row_char (p : I) (L : ℕ) [NeZero L] (u : ℝ) :
    charFun (actualTiltedRowLaw p L : Measure ℝ) u =
      singlePhase p (u*halfLogOdds p)^L := by
  let μ := iid p (Site L)
  let z := halfLogOdds p
  let X (j : ZMod L) (a : Word L) := z*sgn j 0 a
  have hj : Function.Injective (fun j : ZMod L => (j,(0 : ZMod L))) :=
    fun _ _ h => congrArg Prod.fst h
  have ind : iIndepFun (fun (j : Site L) (a : Word L) => z*spin (a j)) μ := by
    exact iIndepFun_pi (X := fun _ b=>z*spin b)
      (fun _ => (measurable_of_finite _).aemeasurable)
  have hX : iIndepFun X μ := ind.precomp hj
  have e : (fun a : Word L=>halfLogOdds p * S (0 : ZMod L) a) =
      (fun a : Word L=>∑ j,X j a) := by
    funext a
    rw [S_sum,mul_sum]
  have ee := congrFun (hX.charFun_map_fun_sum_eq_prod
    (fun j => (measurable_of_finite (X j)).aemeasurable)) u
  change charFun (μ.map (fun a : Word L=>halfLogOdds p * S (0 : ZMod L) a)) u=_
  rw [e,ee,Finset.prod_apply]
  have one (j : ZMod L) :
      charFun (μ.map (X j)) u=singlePhase p (u*z) := by
    have m : μ.map (fun a : Word L=>a (j,0))=bernoulliMeasure true false p := by
      simpa [μ,iid,Function.eval] using
        (Measure.pi_map_eval (fun _ : Site L=>bernoulliMeasure true false p) (j,0))
    change charFun (μ.map ((fun b=>z*spin b) ∘ fun a : Word L => a (j,0))) u=_
    rw [←Measure.map_map (measurable_of_finite _) (measurable_of_finite _),m,single_spin_char]
  simp only [one,prod_const,card_univ,ZMod.card]
  rfl

open scoped Classical Topology NNReal in
private def logTilt (x : ℝ) : ℝ := (Real.log (1+x)-Real.log (1-x))/2

open scoped Classical Topology NNReal in
private theorem logTilt_at_zero : HasDerivAt logTilt 1 0 := by
  have base : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (x:=1) one_ne_zero
  have ha : HasDerivAt (fun x : ℝ => Real.log (1+x)) 1 0 := by
    have b : HasDerivAt Real.log 1 (1+id (0:ℝ)) := by simpa using base
    simpa [Function.comp_def] using b.comp 0 ((hasDerivAt_id (0:ℝ)).const_add 1)
  have hb : HasDerivAt (fun x : ℝ => Real.log (1-x)) (-1) 0 := by
    have b : HasDerivAt Real.log 1 (1-id (0:ℝ)) := by simpa using base
    simpa [Function.comp_def] using b.comp 0 ((hasDerivAt_id (0:ℝ)).const_sub 1)
  unfold logTilt
  convert (ha.sub hb).div_const (2:ℝ) using 1
  norm_num

open scoped Classical Topology NNReal in
private theorem halfLogOdds_as_logTilt (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    halfLogOdds p=logTilt (meanSign p) := by
  unfold halfLogOdds logTilt
  rw [show 1+meanSign p=2*(p:ℝ) by unfold meanSign;ring,
    show 1-meanSign p=2*(1-(p:ℝ)) by unfold meanSign;ring,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) (sub_pos.mpr hq).ne']
  ring

open scoped Classical Topology NNReal in
private theorem nat_sqrt_top : Tendsto (fun n : ℕ=>Real.sqrt (n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

open scoped Classical Topology NNReal in
theorem bias_tends_zero (p : ℕ → I) {ρ : ℝ}
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n=>meanSign (p n)) atTop (𝓝 0) := by
  have h := hm.mul ((tendsto_inv_atTop_zero).comp nat_sqrt_top)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hz : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  change meanSign (p n)*Real.sqrt (n:ℝ)*(Real.sqrt (n:ℝ))⁻¹=meanSign (p n)
  rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]

open scoped Classical Topology NNReal in
private theorem theta_sqrt_limit (p : ℕ → I) {ρ : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n=>halfLogOdds (p n)*Real.sqrt (n:ℝ)) atTop (𝓝 ρ) := by
  have d : ContinuousAt (dslope logTilt 0) 0 :=
    continuousAt_dslope_same.2 logTilt_at_zero.differentiableAt
  have h : Tendsto (fun n=>dslope logTilt 0 (meanSign (p n))) atTop (𝓝 1) := by
    simpa only [dslope_same,logTilt_at_zero.deriv,
      Function.comp_def] using d.tendsto.comp (bias_tends_zero p hm)
  have hh := hm.mul h
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [hp] with n hn
  rw [halfLogOdds_as_logTilt (p n) hn.1 hn.2]
  have hx := sub_smul_dslope logTilt (0:ℝ) (meanSign (p n))
  have z : logTilt 0=0 := by simp [logTilt]
  simp only [sub_zero,z,smul_eq_mul] at hx
  rw [←hx]
  ring

open scoped Classical Topology NNReal in
private theorem sin_read (x : ℝ) : Real.sin x=x*Real.sinc x := by
  by_cases h : x=0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h]
    field_simp

open scoped Classical Topology NNReal in
private theorem cos_read (x : ℝ) :
    Real.cos x-1=-(x^2)*(Real.sinc (x/2))^2/2 := by
  have c : Real.cos x=1-2*(Real.sin (x/2))^2 := by
    calc
      _ = Real.cos (2*(x/2)) := by congr 1; ring
      _ = _ := Real.cos_two_mul_eq_one_sub _
  rw [c,sin_read (x/2)]
  ring

open scoped Classical Topology NNReal in
private theorem row_power_char_limit (p : ℕ → I) {ρ : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ)) (u : ℝ) :
    Tendsto (fun n=>singlePhase (p n) (u*halfLogOdds (p n))^n) atTop
      (𝓝 (Complex.exp (((u*ρ^2:ℝ):ℂ)*Complex.I-((ρ^2*u^2/2:ℝ):ℂ)))) := by
  let z (n : ℕ) := u*halfLogOdds (p n)
  have hscaled : Tendsto (fun n=>z n * Real.sqrt (n:ℝ)) atTop (𝓝 (u*ρ)) := by
    simpa only [z,mul_assoc] using (theta_sqrt_limit p hp hm).const_mul u
  have hz : Tendsto z atTop (𝓝 0) := by
    have h := hscaled.mul ((tendsto_inv_atTop_zero).comp nat_sqrt_top)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    change z n*Real.sqrt (n:ℝ)*(Real.sqrt (n:ℝ))⁻¹=z n
    rw [mul_assoc,mul_inv_cancel₀ hn',mul_one]
  have hz2 : Tendsto (fun n=>z n/2) atTop (𝓝 0) := by simpa using hz.div_const (2:ℝ)
  have ss : Tendsto (fun n=>Real.sinc (z n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.continuousAt (x:=0)).tendsto.comp hz
  have ss2 : Tendsto (fun n=>Real.sinc (z n/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.continuousAt (x:=0)).tendsto.comp hz2
  have hcos : Tendsto (fun n : ℕ=>(n:ℝ)*(Real.cos (z n)-1)) atTop (𝓝 (-(ρ^2*u^2/2))) := by
    have h := (((hscaled.pow 2).neg).mul (ss2.pow 2)).div_const (2:ℝ)
    convert h using 1
    · funext n
      rw [cos_read (z n),mul_pow (z n) (Real.sqrt (n:ℝ)),Real.sq_sqrt (by positivity : 0≤(n:ℝ))]
      ring
    · congr 1
      ring
  have hsin : Tendsto (fun n : ℕ=>(n:ℝ)*(meanSign (p n)*Real.sin (z n))) atTop (𝓝 (u*ρ^2)) := by
    have h := (hm.mul hscaled).mul ss
    convert h using 1
    · funext n
      rw [sin_read (z n)]
      let c := Real.sqrt (n:ℝ)
      have hc : c^2=(n:ℝ) := Real.sq_sqrt (by positivity)
      change (n:ℝ)*(meanSign (p n)*(z n*Real.sinc (z n))) =
        (meanSign (p n)*c)*(z n*c)*Real.sinc (z n)
      rw [←hc]
      ring
    · congr 1
      ring
  let g : ℕ→ℂ := fun n=>singlePhase (p n) (z n)-1
  have hh : Tendsto (fun n : ℕ=>(n:ℂ)*g n) atTop
      (𝓝 (((u*ρ^2:ℝ):ℂ)*Complex.I-((ρ^2*u^2/2:ℝ):ℂ))) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hcos
    have hs := Complex.continuous_ofReal.continuousAt.tendsto.comp hsin
    have hz := hc.add (hs.mul_const Complex.I)
    convert hz using 1
    · funext n
      unfold g singlePhase
      simp only [Function.comp_apply]
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have r := Complex.tendsto_one_add_pow_exp_of_tendsto hh
  exact r.congr (fun n=>by change (1+(singlePhase (p n) (z n)-1))^n=_; congr 1;ring)

open scoped Classical Topology NNReal in
/-- The exact limiting distribution of the scalar local row tilt. -/
def tiltedGaussian (ρ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal (ρ^2) (ρ^2).toNNReal,instIsProbabilityMeasureGaussianReal _ _⟩

open scoped Classical Topology NNReal in
/-- The original local-bias noise fraction, with the exact shifted
unit Gaussian and the same physical posterior kernel. -/
def posteriorFraction (ρ : ℝ) : ℝ :=
  ∫ z,sechSq (ρ*z) ∂gaussianReal ρ (1:ℝ≥0)

open scoped Classical Topology NNReal in
@[simp] theorem posteriorFraction_zero : posteriorFraction 0=1 := by
  simp [posteriorFraction,sechSq]

open scoped Classical Topology NNReal in
/-- Literal row tilt converges to the Gaussian with mean and variance
ρ², also valid at ρ=0, where both are zero. This is not a joint CLT. -/
theorem actual_tilted_row_law_limit (p : ℕ → I) {ρ : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ=>actualTiltedRowLaw (p (n+3)) (n+3)) atTop
      (𝓝 (tiltedGaussian ρ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 (fun u=>?_ )
  simp_rw [actual_tilted_row_char]
  have e : charFun (tiltedGaussian ρ : Measure ℝ) u =
      Complex.exp (((u*ρ^2:ℝ):ℂ)*Complex.I-((ρ^2*u^2/2:ℝ):ℂ)) := by
    change charFun (gaussianReal (ρ^2) (ρ^2).toNNReal) u = _
    rw [charFun_gaussianReal]
    have v : ((ρ^2).toNNReal:ℝ) = ρ^2 := Real.coe_toNNReal _ (sq_nonneg _)
    simp_rw [show (((ρ^2).toNNReal:ℝ≥0):ℂ)=((ρ^2:ℝ):ℂ) by exact_mod_cast v]
    push_cast
    ring
  rw [e]
  exact (row_power_char_limit p hp hm u).comp (tendsto_add_atTop_nat 3)

end
end C183LocalBias
