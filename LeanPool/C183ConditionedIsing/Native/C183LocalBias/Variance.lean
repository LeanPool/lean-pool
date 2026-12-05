/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183LocalBias.TiltLaw
public import LeanPool.C183ConditionedIsing.Native.C183Inference.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The limiting conditional variance under local bias. -/

@[expose] public section
namespace C183LocalBias
open C183Inference C183Posterior C183Dipole C183Gradient
open MeasureTheory ProbabilityTheory Filter Finset unitInterval
noncomputable section

open scoped Classical Topology NNReal in
private theorem sech01 (u : ℝ) : 0≤sechSq u ∧ sechSq u≤1 := by
  unfold sechSq
  refine ⟨by positivity,(inv_le_one₀ (by positivity)).2 ?_⟩
  rw [Real.cosh_sq']
  linarith [sq_nonneg (Real.sinh u)]

open scoped Classical Topology NNReal in
private def sechTest : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨sechSq,(Real.continuous_cosh.pow 2).inv₀ (fun u=>pow_ne_zero _ (Real.cosh_pos u).ne')⟩
    1 (fun x y=>by
      change dist (sechSq x) (sechSq y)≤1
      rw [Real.dist_eq,abs_le]
      have hx := sech01 x
      have hy := sech01 y
      constructor <;> linarith)

open scoped Classical Topology NNReal in
private theorem test_law_identity (p : I) (L : ℕ) [NeZero L] :
    (∫ u,sechTest u ∂(actualTiltedRowLaw p L : Measure ℝ)) =
      E p (fun a : Word L=>sechSq (halfLogOdds p*S (0 : ZMod L) a)) := by
  change (∫ u,sechTest u ∂(iid p (Site L)).map
    (fun a : Word L=>halfLogOdds p*S (0 : ZMod L) a))=_
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  rfl

open scoped Classical Topology NNReal in
private theorem test_limit_identity (ρ : ℝ) :
    (∫ u,sechTest u ∂(tiltedGaussian ρ : Measure ℝ))=posteriorFraction ρ := by
  have h : (gaussianReal ρ (1:ℝ≥0)).map (ρ*·)=(tiltedGaussian ρ : Measure ℝ) := by
    let v : ℝ≥0 := ⟨ρ^2,sq_nonneg _⟩
    have e : (gaussianReal ρ (1:ℝ≥0)).map (ρ*·)=gaussianReal (ρ*ρ) (v*1) :=
      gaussianReal_map_const_mul ρ
    have h : v=(ρ^2).toNNReal := NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
    rw [e,mul_one,h,←pow_two]
    rfl
  have m : Measurable (fun x : ℝ => ρ*x) := by fun_prop
  rw [←h,integral_map m.aemeasurable (by fun_prop)]
  rfl

open scoped Classical Topology NNReal in
private theorem native_row_second (p : I) (L : ℕ) [NeZero L] :
    E p (fun a : Word L=>(S (0 : ZMod L) a)^2) =
      (L:ℝ)+(L:ℝ)*((L:ℝ)-1)*meanSign p^2 := by
  have ex (x y : ZMod L) : E p (fun a : Word L=>sgn x 0 a*sgn y 0 a) =
      meanSign p^2+(if x=y then 1-meanSign p^2 else 0) := by
    by_cases h : x=y
    · subst y
      simp_rw [←pow_two,sgn_sq,e_const]
      simp
    · rw [ite_eq_right h,add_zero]
      have neq : ((x,0) : Site L)≠(y,0) := fun z=>h (congrArg Prod.fst z)
      convert e_spinProd p ({(x,0),(y,0)} : Finset (Site L)) using 1
      · simp [sgn,neq]
      · simp [neq]
  have eq (a : Word L) :
      (S (0 : ZMod L) a)^2 = ∑ x,∑ y,sgn x 0 a*sgn y 0 a := by
    rw [S_sum,pow_two,sum_mul]
    simp_rw [mul_sum]
  simp_rw [eq,e_sum,ex,sum_add_distrib]
  have dd (x : ZMod L) :
      (∑ y : ZMod L,if x=y then 1-meanSign p^2 else 0) = 1-meanSign p^2 := by
    simp_rw [eq_comm (a := x)]
    simp
  simp_rw [dd,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

open scoped Classical Topology NNReal in
private theorem native_row_small_part (p : I) (L : ℕ) [NeZero L] :
    E p (fun a : Word L=>(S (0 : ZMod L) a/(L:ℝ))^2)=
      (L:ℝ)⁻¹+(1-(L:ℝ)⁻¹)*meanSign p^2 := by
  have e (a : Word L) : (S (0 : ZMod L) a/(L:ℝ))^2 =
      ((L:ℝ)^2)⁻¹*(S (0 : ZMod L) a)^2 := by ring
  simp_rw [e,e_const_mul,native_row_second]
  have nz : (L:ℝ)≠0 := by exact_mod_cast (NeZero.ne L)
  field_simp

open scoped Classical Topology NNReal in
private theorem inverse_size_limit : Tendsto (fun n : ℕ=>((n+3:ℕ):ℝ)⁻¹) atTop (𝓝 0) := by
  exact (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 3)))

open scoped Classical Topology NNReal in
/-- The checked finite conditional variance formula has exactly the
Gaussian noise fraction of the original local-bias window as its limit. -/
theorem actual_noise_fraction_limit (p : ℕ → I) {ρ : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ=>noiseFraction (p (n+3)) (n+3)) atTop (𝓝 (posteriorFraction ρ)) := by
  let U (n : ℕ) :=
    E (p (n+3)) (fun a : Word (n+3)=>sechSq (halfLogOdds (p (n+3))*S (0 : ZMod (n+3)) a))
  let P (n : ℕ) :=
    E (p (n+3)) (fun a : Word (n+3)=>
      (S (0 : ZMod (n+3)) a/((n+3:ℕ):ℝ))^2*sechSq (halfLogOdds (p (n+3))*S (0 : ZMod (n+3)) a))
  let M (n : ℕ) := E (p (n+3)) (fun a : Word (n+3)=>(S (0 : ZMod (n+3)) a/((n+3:ℕ):ℝ))^2)
  have hU : Tendsto U atTop (𝓝 (posteriorFraction ρ)) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (actual_tilted_row_law_limit p hp hm)) sechTest
    simpa only [test_law_identity,test_limit_identity,U] using h
  have hb : Tendsto (fun n : ℕ=>meanSign (p (n+3))) atTop (𝓝 0) := by
    exact (bias_tends_zero p hm).comp (tendsto_add_atTop_nat 3)
  have hM : Tendsto M atTop (𝓝 0) := by
    have h := inverse_size_limit.add
      (((tendsto_const_nhds (x:= (1:ℝ))).sub inverse_size_limit).mul (hb.pow 2))
    simpa only [M,native_row_small_part,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using h
  have p0 (n : ℕ) : 0≤P n := by
    unfold P E
    apply integral_nonneg
    intro a
    exact mul_nonneg (sq_nonneg _) (sech01 _).1
  have pM (n : ℕ) : P n≤M n := by
    unfold P M E
    apply integral_mono (finiteIntegrable _ _) (finiteIntegrable _ _)
    intro a
    exact mul_le_of_le_one_right (sq_nonneg _) (sech01 _).2
  have hP : Tendsto P atTop (𝓝 0) := squeeze_zero p0 pM hM
  let B (n : ℕ) := 1-meanSign (p (n+3))^2
  let D (n : ℕ) := 1-((n+3:ℕ):ℝ)⁻¹
  have b : Tendsto B atTop (𝓝 1) := by
    simpa only [B,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (hb.pow 2)
  have d : Tendsto D atTop (𝓝 1) := by
    simpa only [D,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub inverse_size_limit
  have lim := (b.div d one_ne_zero).mul (hU.sub hP)
  simp only [div_self one_ne_zero,sub_zero,one_mul] at lim
  refine lim.congr (fun n=>?_ )
  let L := n+3
  have l0 : (L:ℝ)≠0 := by exact_mod_cast (show n+3≠0 by omega)
  have l1 : (L:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1<n+3 by omega)))
  have el : B n/D n=(1-meanSign (p L)^2)*(L:ℝ)/((L:ℝ)-1) := by
    have Z : D n=((L:ℝ)-1)/(L:ℝ) := by unfold D; change 1-(L:ℝ)⁻¹=_;field_simp
    rw [Z]
    simp only [B,L]
    field_simp
  have ep : U n-P n=
      E (p L) (fun a : Word (n+3)=>
        (1-(S (0 : ZMod (n+3)) a/(L:ℝ))^2)*sechSq (halfLogOdds (p L)*S (0 : ZMod (n+3)) a)) := by
    unfold U P
    simp_rw [sub_mul,one_mul,e_sub]
    rfl
  change (B n/D n)*(U n-P n)=_
  rw [el,ep]
  rfl

open scoped Classical Topology NNReal in
/-- Mean-square convergence of the original data-conditioned current
variance at its stipulated deterministic L k₂ scale. The expectation at
each size is over the unchanged iid marks that generate the true unsigned
physical field. This makes no claim about the Gibbs log-odds variance or
the joint Gaussian decomposition. -/
theorem actual_posterior_variance_L2_limit (p : ℕ → I) (k₂ : ℕ → ℝ) {ρ ℓ t : ℝ} (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hm : Tendsto (fun n => meanSign (p n) * Real.sqrt (n : ℝ)) atTop (𝓝 ρ))
    (hk : Tendsto (fun n : ℕ=>(n:ℝ)*k₂ n) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun a : Word (n+3)=>
      ((k₂ (n+3))^2*posteriorVariance (p (n+3)) t (Function.curry a)-
        ℓ^2*posteriorFraction ρ/16)^2)) atTop (𝓝 0) := by
  let A (n : ℕ) := ((n+3:ℕ):ℝ)*k₂ (n+3)
  let B (n : ℕ) := noiseFraction (p (n+3)) (n+3)/16
  let Y (n : ℕ) (a : Word (n+3)) := normalizedPosteriorVariance (p (n+3)) t a
  let G := ℓ^2*posteriorFraction ρ/16
  let D (n : ℕ) := (A n)^2*B n-G
  have hA : Tendsto A atTop (𝓝 ℓ) := hk.comp (tendsto_add_atTop_nat 3)
  have hB : Tendsto B atTop (𝓝 (posteriorFraction ρ/16)) :=
    (actual_noise_fraction_limit p hp hm).div_const 16
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := ((hA.pow 2).mul hB).sub (tendsto_const_nhds (x:=G))
    have g : ℓ^2*(posteriorFraction ρ/16)-G=0 := by unfold G;ring
    simpa only [D,g] using h
  let C := 240*Real.exp (3/8)
  have hC : Tendsto (fun n : ℕ=>C/((n+3:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using inverse_size_limit.const_mul C
  have upper :
      Tendsto (fun n : ℕ=>2*((A n)^4*(C/((n+3:ℕ):ℝ)))+2*(D n)^2) atTop (𝓝 0) := by
    have h := (((hA.pow 4).mul hC).const_mul 2).add ((hD.pow 2).const_mul 2)
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using h
  refine squeeze_zero'
    (Eventually.of_forall (fun n=>by unfold E; exact integral_nonneg (fun _=>sq_nonneg _))) ?_ upper
  filter_upwards [((tendsto_add_atTop_nat 3).eventually hp)] with n hn
  have l0 : ((n+3:ℕ):ℝ)≠0 := by exact_mod_cast (show n+3≠0 by omega)
  have one (a : Word (n+3)) :
      (k₂ (n+3))^2*posteriorVariance (p (n+3)) t (Function.curry a) = (A n)^2*Y n a := by
    unfold A Y normalizedPosteriorVariance
    field_simp
  simp_rw [one]
  change E (p (n+3)) (fun a : Word (n+3)=>((A n)^2*Y n a-G)^2)≤_
  have pt (a : Word (n+3)) : ((A n)^2*Y n a-G)^2≤
      (2*(A n)^4)*(Y n a-B n)^2+2*(D n)^2 := by
    unfold D
    nlinarith only [sq_nonneg ((A n)^2*(Y n a-B n)-((A n)^2*B n-G))]
  have h := integral_mono (finiteIntegrable (p (n+3)) _) (finiteIntegrable (p (n+3)) _) pt
  change E (p (n+3)) _≤ E (p (n+3)) _ at h
  apply h.trans
  rw [e_add,e_const_mul,e_const]
  have b0 : E (p (n+3)) (fun a : Word (n+3)=>(Y n a-B n)^2)≤C/((n+3:ℕ):ℝ) := by
    exact actual_posterior_variance_concentration (L:=n+3) (by omega) (p (n+3)) hn.1 hn.2 ht
  have cb := mul_le_mul_of_nonneg_left b0 (show 0≤2*(A n)^4 by positivity)
  linarith only [cb]

end
end C183LocalBias
