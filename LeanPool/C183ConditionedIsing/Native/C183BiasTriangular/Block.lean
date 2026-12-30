/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.CurrentBlocks
import all LeanPool.C183ConditionedIsing.Native.C183BiasLimit.FixedBias
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rare endpoint-compatible DRE9 block characteristic estimate. The block is the same
physical retained block of centered mark triples, not a proxy with a fitted variance. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasTriangular

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private def blockBound (b : ℕ) : ℝ := (Fintype.card (LocalOrigin b):ℝ)*Fintype.card Corner

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem actual_block_bounded (b : ℕ) (p : I) (w : LocalVertex b → Bool) :
    |localCenteredBlock p w|≤blockBound b := by
  have mark (i : LocalVertex b) : |centered p (w i)|≤2 := by
    have p0 := (p.property).1
    have p1 := (p.property).2
    cases w i <;> simp [centered,spin,abs_le] <;> constructor <;> linarith
  unfold localCenteredBlock blockBound
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : LocalOrigin b, ∑ c : Corner, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro c _
      have a : |cubicSign c|=1 := by by_cases h : c.1 <;> simp [cubicSign,h]
      rw [abs_mul,abs_div,a]
      norm_num
      have hs : (univ.erase c).card=3 := by simp [Fintype.card_prod,Corner]
      have hp : |∏ k ∈ univ.erase c,centered p (w (localCornerVertex j k))|≤8 := by
        rw [Finset.abs_prod]
        calc
          _≤∏ _ ∈ univ.erase c, (2:ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => mark _)
          _=8 := by rw [Finset.prod_const,hs]; norm_num
      linarith only [hp]
    _ = _ := by simp

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private def blockVar (b : ℕ) (p : I) : ℝ :=
    ((b-1:ℕ):ℝ)^2 *siteVariance p

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private def blockCF (b : ℕ) (p : I) (x : ℝ) : ℂ :=
    charFun ((biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) p)) x

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem imag_phase_bound {x y A : ℝ} (hA : |y| ≤ A) (small : |x| * A ≤ 1) :
    ‖Complex.exp ((x*y:ℝ)*Complex.I)-(1+(x*y:ℝ)*Complex.I-((x*y)^2:ℝ)/2)‖≤
      Real.exp 1*(|x| *A)*(x^2*y^2) := by
  let z : ℂ := (x*y:ℝ)*Complex.I
  have zn : ‖z‖=|x| *|y| := by simp [z]
  have zs : ‖z‖≤1 := by rw [zn]; exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans small
  have zpow : z^2=-((x*y)^2:ℝ) := by
    simp only [z,mul_pow,Complex.I_sq]
    push_cast
    ring
  have sz : (∑ m ∈ range 3, z^m / (m.factorial:ℂ)) =
      1+(x*y:ℝ)*Complex.I-((x*y)^2:ℝ)/2 := by
    norm_num [sum_range_succ,zpow]
    unfold z
    push_cast
    ring
  change ‖Complex.exp z-_‖≤_
  rw [←sz]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans ?_
  have hx : ‖z‖ ≤ |x| *A := by rw [zn]; gcongr
  have hva : ‖z‖^2=x^2*y^2 := by
    rw [zn,mul_pow,sq_abs,sq_abs]
  calc
    _≤‖z‖^3*Real.exp 1 := by gcongr
    _=(Real.exp 1*‖z‖)*(x^2*y^2) := by rw [pow_succ,hva]; ring
    _≤_ := by gcongr

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem blockCF_second_order {b : ℕ} [NeZero b] (b3 : 3 ≤ b)
    (p : I) (x : ℝ) (small : |x| * blockBound b ≤ 1) :
    ‖blockCF b p x-(1-((x^2*blockVar b p:ℝ):ℂ)/2)‖≤
      Real.exp 1*(|x| *blockBound b)*(x^2*blockVar b p) := by
  let f : (LocalVertex b→Bool)→ℝ := localCenteredBlock p
  let μ := biasedWords p (LocalVertex b)
  let e (w : LocalVertex b→Bool) := Complex.exp ((x*f w:ℝ)*Complex.I)
  let a (w : LocalVertex b→Bool) : ℂ :=
    1+(x*f w:ℝ)*Complex.I-((x*f w)^2:ℝ)/2
  let R := Real.exp 1*(|x| *blockBound b)*x^2
  have mom := actual_biased_local_block_moments p b b3
  have ei : blockCF b p x=∫ w,e w ∂μ := by
    rw [blockCF,charFun_apply_real,
      integral_map (measurable_of_finite f).aemeasurable (by fun_prop)]
    simp [e,f,μ]
  have ai : (∫ w,a w ∂μ)=1-((x^2*blockVar b p:ℝ):ℂ)/2 := by
    have aeq (w : LocalVertex b→Bool) : a w=1+
        ((x:ℂ)*Complex.I)*(f w:ℂ)-((x:ℂ)^2/2)*((f w)^2:ℝ) := by
      simp only [a,Complex.ofReal_pow,Complex.ofReal_mul]
      ring
    simp_rw [aeq]
    rw [integral_sub (finiteInt p _) (finiteInt p _),integral_add (finiteInt p _) (finiteInt p _),
      integral_const_mul,integral_const_mul,integral_const]
    have c1 : (∫ w,(f w:ℂ) ∂μ) = 0 := by
      rw [integral_complex_ofReal]; exact_mod_cast mom.1
    have c2 : (∫ w,((f w)^2:ℝ) ∂μ : ℂ) = (blockVar b p:ℝ) := by
      rw [integral_complex_ofReal,mom.2]; rfl
    rw [c1,c2]
    simp [Measure.real_def,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [ei,←ai,←integral_sub (finiteInt p e) (finiteInt p a)]
  calc
    _≤∫ w,‖e w-a w‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ w,R*(f w)^2 ∂μ := by
      apply integral_mono (finiteInt p _) (finiteInt p _)
      intro w
      have h := imag_phase_bound (x:=x) (actual_block_bounded b p w) small
      convert h using 1
      unfold R
      ring
    _=_ := by rw [integral_const_mul,mom.2]; unfold R blockVar; ring

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem pow_diff (a d : ℂ) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) (n : ℕ) :
    ‖a^n-d^n‖≤(n:ℝ)*‖a-d‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖d^n‖≤1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hd
    rw [pow_succ,pow_succ,show a^n*a-d^n*d=(a^n-d^n)*a+d^n*(a-d) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (by simpa using ih))
      (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (a-d)))

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private def localArgument (p : I) (L b : ℕ) (u : ℝ) : ℝ :=
    u/(((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private def localGaussRate (L b : ℕ) (u : ℝ) : ℝ :=
    (blockFactor b*u)^2/(2*((L/b:ℕ):ℝ)^2)

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem localRate_nonneg (L b : ℕ) (u : ℝ) : 0≤localGaussRate L b u := by
  unfold localGaussRate
  positivity

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem actual_retained_block_triangular_error {L b : ℕ} [NeZero b]
    (b3 : 3 ≤ b) (Lb : b ≤ L) (p : I) (hp : 0 < siteVariance p) (u : ℝ)
    (small : |localArgument p L b u| * blockBound b ≤ 1) (smallG : localGaussRate L b u ≤ 1) :
    dist (frozen p L b u) (gaussianChar (blockFactor b*u)) ≤
      Real.exp 1*(|localArgument p L b u| *blockBound b)*(blockFactor b*u)^2 +
        (blockFactor b*u)^2/2*localGaussRate L b u := by
  let q : ℝ := ((L/b:ℕ):ℝ)
  let x := localArgument p L b u
  let v := localGaussRate L b u
  let t := blockFactor b*u
  let z := blockCF b p x
  let w : ℂ := Complex.exp (-(v:ℂ))
  have b0 : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have q0 : 0<q := by change 0<((L/b:ℕ):ℝ); exact_mod_cast Nat.div_pos Lb (show 0<b by omega)
  have sd0 : 0<siteStandardDeviation p := Real.sqrt_pos.2 hp
  have v0 : 0≤v := localRate_nonneg L b u
  have qv : q^2*v=t^2/2 := by
    unfold v localGaussRate
    change q^2*(t^2/(2*q^2))=_
    field_simp [q0.ne']
  have xv : x^2*blockVar b p=2*v := by
    unfold x localArgument blockVar v localGaussRate blockFactor
    change (u/(q*(b:ℝ)*siteStandardDeviation p))^2 *
       (((b-1:ℕ):ℝ)^2*siteVariance p)= 2*((((b-1:ℕ):ℝ)/(b:ℝ)*u)^2/(2*q^2))
    rw [←Real.sq_sqrt hp.le]
    change (u/(q*(b:ℝ)*siteStandardDeviation p))^2 *
       (((b-1:ℕ):ℝ)^2*siteStandardDeviation p^2)=_
    field_simp [b0.ne',q0.ne',sd0.ne']
  have zm : ‖z‖≤1 := by
    unfold z blockCF
    have inst : IsProbabilityMeasure
        ((biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) p)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
    exact norm_charFun_le_one _
  have wm : ‖w‖≤1 := by
    unfold w
    rw [←Complex.ofReal_neg,←Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr v0)
  have Az : ‖z-(1-(v:ℂ))‖≤Real.exp 1*(|x| *blockBound b)*(2*v) := by
    have hx := blockCF_second_order b3 p x small
    rw [xv,Complex.ofReal_mul,Complex.ofReal_ofNat,show (2:ℂ)*(v:ℂ)/2=(v:ℂ) by ring] at hx
    exact hx
  have Aw : ‖w-(1-(v:ℂ))‖≤v^2 := by
    have e : ‖-(v:ℂ)‖=v := by simp [abs_of_nonneg v0]
    have h := Complex.norm_exp_sub_one_sub_id_le (x:= -(v:ℂ)) (by rw [e]; exact smallG)
    unfold w
    rw [e,sub_sub] at h
    simpa only [←sub_eq_add_neg] using h
  have zw : ‖z-w‖≤Real.exp 1*(|x| *blockBound b)*(2*v)+v^2 := by
    rw [show z-w=(z-(1-(v:ℂ)))-(w-(1-(v:ℂ))) by ring]
    exact (norm_sub_le _ _).trans (add_le_add Az Aw)
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  have fz : frozen p L b u=z^((L/b)^2) := by
    rw [frozen,dite_eq_right L0,finite_block_char_power (b3.trans Lb)]
    unfold z blockCF x localArgument
    congr 2
    ring
  have gw : gaussianChar t=w^((L/b)^2) := by
    unfold w
    rw [←Complex.exp_natCast_mul,gaussianChar]
    congr 1
    have id : q^2*(-v)= -(t^2)/2 := by linarith only [qv]
    have h := congrArg (fun r : ℝ=>(r:ℂ)) id
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_div,
      Complex.ofReal_ofNat] at h
    push_cast
    simpa [q,Complex.ofReal_pow] using h.symm
  rw [fz,show blockFactor b*u=t from rfl,gw,dist_eq_norm]
  refine (pow_diff z w zm wm _).trans ?_
  rw [Nat.cast_pow,show ((L/b:ℕ):ℝ)=q from rfl]
  apply (mul_le_mul_of_nonneg_left zw (sq_nonneg q)).trans_eq
  calc
    _ = Real.exp 1*(|x| *blockBound b)*(2*(q^2*v))+(q^2*v)*v := by ring
    _ = _ := by rw [qv]; ring

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem localExposureGrows (p : ℝ → I) (L : ℝ → ℕ)
    (side : Tendsto L atTop atTop)
    (grow : Tendsto (fun β => (L β : ℝ) * siteStandardDeviation (p β)) atTop atTop)
    {b : ℕ} (bp : 0 < b) :
    Tendsto (fun β=>((L β/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation (p β)) atTop atTop := by
  have h : Tendsto (fun β=>((L β:ℝ)*siteStandardDeviation (p β))/2) atTop atTop := by
    simpa only [div_eq_mul_inv] using grow.atTop_mul_const (show 0<(2:ℝ)⁻¹ by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [side.eventually_ge_atTop (2*b)] with β H
  have bL : (2:ℝ)*(b:ℝ)≤L β := by exact_mod_cast H
  have m : ((L β%b:ℕ):ℝ)≤b := by exact_mod_cast (Nat.mod_lt (L β) bp).le
  have sum : (b:ℝ)*((L β/b:ℕ):ℝ)+((L β%b:ℕ):ℝ)=L β := by
    exact_mod_cast Nat.div_add_mod (L β) b
  have eq : (L β:ℝ)/2≤((L β/b:ℕ):ℝ)*(b:ℝ) := by nlinarith only [bL,m,sum]
  have r :=
    mul_le_mul_of_nonneg_right eq (show 0≤siteStandardDeviation (p β) from Real.sqrt_nonneg _)
  convert r using 1
  ring

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
private theorem frozen_triangular_limit (p : ℝ → I) (L : ℝ → ℕ)
    (hp : ∀ᶠ β : ℝ in atTop, 0 < siteVariance (p β))
    (side : Tendsto L atTop atTop)
    (grow : Tendsto (fun β => (L β : ℝ) * siteStandardDeviation (p β)) atTop atTop)
    {b : ℕ} [NeZero b] (b3 : 3 ≤ b) (u : ℝ) :
    Tendsto (fun β=>frozen (p β) (L β) b u) atTop (𝓝 (gaussianChar (blockFactor b*u))) := by
  have bp : 0<b := by omega
  have x : Tendsto (fun β=>localArgument (p β) (L β) b u) atTop (𝓝 0) := by
    simpa [localArgument,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (localExposureGrows p L side grow bp)).const_mul u
  have q2 : Tendsto (fun β=>((L β/b:ℕ):ℝ)^2) atTop atTop := by
    have H := (actual_number_of_fixed_blocks_grows bp).comp side
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.comp H
  have v : Tendsto (fun β=>localGaussRate (L β) b u) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp q2).const_mul ((blockFactor b*u)^2/2)
    convert H using 1
    · ext β
      simp only [localGaussRate,Function.comp_apply]
      ring
    · simp
  have A : Tendsto (fun β=>|localArgument (p β) (L β) b u| *blockBound b) atTop (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).comp x).mul_const (blockBound b)
  have E := ((A.const_mul (Real.exp 1)).mul_const ((blockFactor b*u)^2)).add
    (v.const_mul ((blockFactor b*u)^2/2))
  simp only [mul_zero,zero_mul,add_zero] at E
  apply Metric.tendsto_nhds.2
  intro ε ep
  filter_upwards [side.eventually_ge_atTop b,hp,A.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1)),
    v.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1)),E.eventually (Iio_mem_nhds ep)]
    with β Lb pv a vg e
  exact (actual_retained_block_triangular_error b3 Lb (p β) pv u a vg).trans_lt e

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183Blocks C183Fair C183Gradient C183X in
/-- The DRE9 vertical current on the literal periodic square obeys the standard
normal law for arbitrary temperature-dependent biases. Only the actual exposed
number of cubic triples must diverge: the condition is
`L * sqrt(4*(p*(1-p))^3) → ∞`. No convergence of `p` is required. -/
theorem actual_triangular_native_current_char (p : ℝ → I) (L : ℝ → ℕ)
    (hp : ∀ᶠ β : ℝ in atTop, 0 < siteVariance (p β))
    (side : Tendsto L atTop atTop)
    (grow : Tendsto (fun β => (L β : ℝ) * siteStandardDeviation (p β)) atTop atTop)
    (u : ℝ) :
    Tendsto (fun β=>charFun (normalizedCurrentLaw (p β) (L β) : Measure ℝ) u)
      atTop (𝓝 (charFun (standardGaussian : Measure ℝ) u)) := by
  have cg : charFun (standardGaussian : Measure ℝ) u=gaussianChar u := by
    change charFun (gaussianReal 0 (1:ℝ≥0)) u=_
    simp [charFun_gaussianReal,gaussianChar,Complex.ofReal_pow]
    ring_nf
  rw [cg]
  apply Metric.tendsto_nhds.2
  intro ε ep
  have small1 := (seam_limit_small u).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have G : Continuous gaussianChar := by unfold gaussianChar; fun_prop
  have hG : Tendsto (fun b : ℕ=>gaussianChar (blockFactor b*u)) atTop (𝓝 (gaussianChar u)) := by
    simpa [Function.comp_def] using
      (G.continuousAt.tendsto.comp (blockFactor_tends_one.mul_const u))
  obtain ⟨b,b3,es,eg⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (small1.and (Metric.tendsto_nhds.1 hG (ε/4) (by positivity)))).exists
  have bp : 0<b := by omega
  let : NeZero b := ⟨Nat.ne_of_gt bp⟩
  have eqb : blockFactor b=((b:ℝ)-1)/(b:ℝ) := by
    unfold blockFactor
    rw [Nat.cast_sub (by omega : 1≤b),Nat.cast_one]
  have ob : Tendsto (fun L : ℕ=>|u| *Real.sqrt (16*seamRelativeVariance L b)) atTop
      (𝓝 (|u| *Real.sqrt (1-(blockFactor b)^2))) := by
    have t := (true_seam_variance_limit (by omega : 2≤b)).const_mul (16:ℝ)
    have h : 16 * ((1 - (((b : ℝ) - 1) / (b : ℝ)) ^ 2) / 16) =
        1 - (((b : ℝ) - 1) / (b : ℝ)) ^ 2 := by ring
    simpa only [Function.comp_def, h, eqb] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp t).const_mul |u|
  have ev := (ob.comp side).eventually (Iio_mem_nhds (Set.mem_Iio.mp es))
  have ec := ((remainder_tends_zero bp u).comp side).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have ef :=
    Metric.tendsto_nhds.1 (frozen_triangular_limit p L hp side grow b3 u) (ε/4) (by positivity)
  filter_upwards [side.eventually_ge_atTop b,hp,ev,ec,ef] with β Lb pv hl hc hf
  let F := charFun (normalizedCurrentLaw (p β) (L β) : Measure ℝ) u
  let K := keptChar (p β) (L β) b u
  let W := frozen (p β) (L β) b u
  let G := gaussianChar (blockFactor b*u)
  have A : dist F K<ε/4 :=
    (seam_char_error (b3.trans Lb) (p β) pv b u).trans_lt (Set.mem_Iio.mp hl)
  have B : dist K W<ε/4 := (rescale_char_error b3 Lb (p β) pv u).trans_lt (Set.mem_Iio.mp hc)
  have C : dist W G<ε/4 := hf
  have D : dist G (gaussianChar u)<ε/4 := eg
  have t1 := dist_triangle F K (gaussianChar u)
  have t2 := dist_triangle K W (gaussianChar u)
  have t3 := dist_triangle W G (gaussianChar u)
  change dist F (gaussianChar u)<ε
  linarith only [A,B,C,D,t1,t2,t3]

end C183BiasTriangular
