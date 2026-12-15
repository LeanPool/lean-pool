/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Inference.RowMoment
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The posterior current variance given row observations. -/

@[expose] public section
namespace C183Inference
open C183Dipole C183Posterior C183Gradient C183Unsigned C183X Finset
open MeasureTheory ProbabilityTheory unitInterval
noncomputable section

open scoped Classical in
theorem finiteMemLp {A : Type*} [Finite A] {μ : Measure (A → Bool)} [IsFiniteMeasure μ]
    (f : (A → Bool) → ℝ) : MemLp f 2 μ := by
  let : Fintype (A → Bool) := Fintype.ofFinite _
  refine (memLp_top_of_bound (measurable_of_finite f).aestronglyMeasurable
      (∑ a, ‖f a‖) ?_).mono_exponent (by simp)
  exact Filter.Eventually.of_forall
    (fun a => single_le_sum (fun j _=> norm_nonneg (f j)) (mem_univ a))

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- Exact posterior variance read from the full actual field magnitude. -/
def posteriorVariance (p : I) (t : ℝ) (a : Mark L) : ℝ :=
  conditioned p t a (fun b=>verticalCurrent b ^ 2) - (conditioned p t a verticalCurrent)^2

open scoped Classical in
/-- The squared hyperbolic secant of `u`. -/
def sechSq (u : ℝ) : ℝ := (Real.cosh u ^ 2)⁻¹

open scoped Classical in
/-- The posterior variance contribution of row `y`, combining its weight and orientation
uncertainty. -/
def posteriorTerm (p : I) (y : ZMod L) (a : Word L) : ℝ :=
  (W y a)^2 * sechSq (halfLogOdds p * S y a)

open scoped Classical in
/-- The posterior variance of vertical current divided by the squared torus side length. -/
def normalizedPosteriorVariance (p : I) (t : ℝ) (a : Word L) : ℝ :=
  posteriorVariance p t (Function.curry a)/(L:ℝ)^2

open scoped Classical in
/-- The deterministic finite size version of the original conditional noise fraction.
It is an expectation on the true iid marks, not a limiting Gaussian surrogate. -/
def noiseFraction (p : I) (L : ℕ) [NeZero L] : ℝ :=
  (1-meanSign p^2)*(L:ℝ)/((L:ℝ)-1) *
  E p (fun a : Word L => (1-(S (0 : ZMod L) a/(L:ℝ))^2)*sechSq (halfLogOdds p*S (0 : ZMod L) a))

open scoped Classical in
private def rowProb (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) : I :=
  ⟨rowPosterior p a y true,by
    obtain ⟨ht,hf,e⟩ := row_posterior_normalized p hp hq a y
    exact ⟨ht.le,(le_add_of_nonneg_right hf.le).trans_eq e⟩⟩

open scoped Classical in
private abbrev posLaw (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) : Measure (Code L) :=
  Measure.pi (fun y : ZMod L => bernoulliMeasure true false (rowProb p hp hq a y))

open scoped Classical in
private theorem posLaw_single (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (w : Code L) :
    (posLaw p hp hq a).real {w}=∏ y,rowPosterior p a y (w y) := by
  simp only [Measure.real_def,Measure.pi_singleton,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro y _
  have s := (row_posterior_normalized p hp hq a y).2.2
  change (bernoulliMeasure true false (rowProb p hp hq a y)).real {w y}=_
  cases h : w y
  · have e : 1-rowPosterior p a y true=rowPosterior p a y false := by linarith
    simp [rowProb,e]
  · simp [rowProb]

open scoped Classical in
private def codeCurrent (a : Mark L) (d : Code L) : ℝ :=
  ∑ y,spin (d y)*canonicalWeight a y

open scoped Classical in
private theorem posterior_expectation (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    {t : ℝ} (ht : 0 < t) (a : Mark L) (f : ℝ → ℝ) :
    conditioned p t a (fun b=>f (verticalCurrent b))
      =∫ d,f (codeCurrent a d) ∂posLaw p hp hq a := by
  have h := (actual_conditioned_native_joint_law p hp hq ht a (fun _ v=>f v)).2
  rw [h,integral_fintype]
  · simp [posLaw_single,smul_eq_mul,codeCurrent]
  · rw [← integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical in
private theorem variance_bit (p : I) :
    variance spin (bernoulliMeasure true false p) = 4*(p:ℝ)*(1-(p:ℝ)) := by
  rw [variance_eq_sub (finite_singlep p)]
  simp only [Pi.pow_apply,spin_square,integral_const,probReal_univ,one_smul]
  rw [integral_bernoulliMeasure]
  simp [spin]
  ring
where
  finite_singlep (q : I) : MemLp spin 2 (bernoulliMeasure true false q) := by
    refine (memLp_top_of_bound (measurable_of_finite spin).aestronglyMeasurable 1 ?_).mono_exponent
      (by simp)
    exact Filter.Eventually.of_forall (by simp [Real.norm_eq_abs])

open scoped Classical in
private theorem variance_factor_sech (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L)
    (y : ZMod L) :
    4*(rowProb p hp hq a y:ℝ)*(1-(rowProb p hp hq a y:ℝ))=
      sechSq (halfLogOdds p*rowScore (canon a) y) := by
  change 4*rowPosterior p a y true*(1-rowPosterior p a y true)=_
  have h := (row_posterior_normalized p hp hq a y).2.2
  rw [show 1-rowPosterior p a y true=rowPosterior p a y false by linarith,
    actual_row_posterior_exponential p hp hq,actual_row_posterior_exponential p hp hq]
  have ex (z : ℝ) : Real.exp z * Real.exp (-z) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  let z := halfLogOdds p*rowScore (canon a) y
  change 4*(Real.exp (1*z)/(2*Real.cosh z))*
    (Real.exp ((-1)*z)/(2*Real.cosh z))=(Real.cosh z^2)⁻¹
  rw [one_mul,neg_one_mul]
  field_simp [(Real.cosh_pos z).ne']
  nlinarith only [ex z]

open scoped Classical in
private theorem actual_view (a : Word L) (y : ZMod L) (p : I) :
    (canonicalWeight (Function.curry a) y)^2 *
      sechSq (halfLogOdds p*rowScore (canon (Function.curry a)) y) = posteriorTerm p y a := by
  let b := Function.curry a
  have W' : rowCurrent b y=spin (orientation b y)*rowCurrent (canon b) y := by
    simpa only [recover_marks] using row_current_action (canon b) (orientation b) y
  have S' : rowScore b y=spin (orientation b y)*rowScore (canon b) y := by
    simpa only [recover_marks] using rowScore_action (canon b) (orientation b) y
  change _ = (rowCurrent b y)^2*sechSq (halfLogOdds p*rowScore b y)
  unfold canonicalWeight
  change (rowCurrent (canon b) y)^2*sechSq (halfLogOdds p*rowScore (canon b) y) = _
  rw [W',S',mul_pow,spin_square,one_mul]
  cases orientation b y <;> simp [spin,sechSq,Real.cosh_neg]

open scoped Classical in
/-- Each summand in the observed-fiber variance comes from the literal row
posterior, and the data law is exactly the original real magnitude map. -/
theorem actual_posterior_variance_sum (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    {t : ℝ} (ht : 0 < t) (a : Word L) :
    posteriorVariance p t (Function.curry a)=∑ y,posteriorTerm p y a := by
  let b := Function.curry a
  let μ := posLaw p hp hq b
  let X (y : ZMod L) (d : Code L) := spin (d y)*canonicalWeight b y
  have hInd : iIndepFun X μ := by
    exact iIndepFun_pi
      (X := fun y d=>spin d*canonicalWeight b y)
      (fun y => (measurable_of_finite (fun d=>spin d*canonicalWeight b y)).aemeasurable)
  have e (y : ZMod L) : Var[X y;μ] =
      (canonicalWeight b y)^2 *
        (4*(rowProb p hp hq b y:ℝ)*(1-(rowProb p hp hq b y:ℝ))) := by
    have me : Measurable fun (d : Code L) => d y := measurable_pi_apply y
    have hm : μ.map (fun (d : Code L) => d y) =
      bernoulliMeasure true false (rowProb p hp hq b y) := by
      simpa [μ,posLaw,Function.eval] using
        (Measure.pi_map_eval (fun j : ZMod L=>bernoulliMeasure true false (rowProb p hp hq b j)) y)
    change Var[fun d=>spin (d y)*canonicalWeight b y;μ] = _
    rw [variance_mul_const]
    change Var[spin ∘ (fun d : Code L => d y);μ] * _ = _
    rw [← variance_map (measurable_of_finite spin).aemeasurable me.aemeasurable,hm,variance_bit]
    ring
  change posteriorVariance p t b=_
  have em : conditioned p t b verticalCurrent=∫ d,codeCurrent b d ∂μ := by
    simpa only [id_eq] using posterior_expectation p hp hq ht b id
  rw [posteriorVariance,posterior_expectation p hp hq ht b (·^2),em]
  trans Var[codeCurrent b;μ]
  · rw [variance_eq_sub (finiteMemLp (codeCurrent b))]
    rfl
  · unfold codeCurrent
    change Var[fun d=>∑ y,X y d;μ]=_
    rw [variance_fun_sum (fun y=>finiteMemLp (X y))]
    apply sum_congr rfl
    intro y _
    rw [sum_eq_single y]
    · rw [covariance_self (measurable_of_finite _).aemeasurable,e,variance_factor_sech p hp hq]
      exact actual_view a y p
    · intro z _ hz
      exact (hInd.indepFun hz.symm).covariance_eq_zero (finiteMemLp _) (finiteMemLp _)
    · simp

open scoped Classical in
theorem row_score_same_law (p : I) (y : ZMod L) (f : ℝ → ℝ) :
    E p (fun a=>f (S y a))=E p (fun a=>f (S (0 : ZMod L) a)) := by
  let e : Equiv.Perm (Site L) := (Equiv.refl _).prodCongr (Equiv.addRight y)
  have eq (a : Word L) : S (0 : ZMod L) (a ∘ e)=S y a := by
    simp only [S_sum]
    apply sum_congr rfl
    intro x _
    change spin (a (x,0+y))=_
    rw [zero_add]
    rfl
  have h := e_perm p e (fun a => f (S (0 : ZMod L) a))
  simp_rw [eq] at h
  exact h

open scoped Classical in
/-- Exact average of the data-measurable normalized posterior variance. -/
theorem actual_posterior_variance_mean (hL : 3 ≤ L) (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    {t : ℝ} (ht : 0 < t) :
    E p (normalizedPosteriorVariance (L:=L) p t) = noiseFraction p L /16 := by
  let f (v : ℝ) := sechSq (halfLogOdds p*v)
  let g (v : ℝ) := ((L:ℝ)^2-v^2)*f v
  have row_eq (y : ZMod L) :
      E p (posteriorTerm p y) =
        (1-meanSign p^2)/(16*((L:ℝ)-1))* E p (fun a => g (S (0 : ZMod L) a)) := by
    change E p (fun a=>(W y a)^2*f (S y a))=_
    rw [actual_weighted_row_second hL p y f]
    congr 1
    exact row_score_same_law p y g
  change E p (fun a => posteriorVariance p t (Function.curry a)/(L:ℝ)^2)=_
  simp_rw [actual_posterior_variance_sum p hp hq ht,div_eq_inv_mul,e_const_mul,e_sum,row_eq,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h0 : (L:ℝ)≠0 := by exact_mod_cast (NeZero.ne L)
  have h1 : (L:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1<L by omega)))
  have eq : E p (fun a : Word L => (1-(S (0 : ZMod L) a/(L:ℝ))^2)*f (S (0 : ZMod L) a)) =
        ((L:ℝ)^2)⁻¹ * E p (fun a=>g (S (0 : ZMod L) a)) := by
    rw [←e_const_mul]
    congr 1
    funext a
    unfold g
    field_simp
  unfold noiseFraction
  change _ = (16:ℝ)⁻¹*((1-meanSign p^2)*(L:ℝ)/((L:ℝ)-1)*E p (fun a : Word L =>
    (1-(S (0 : ZMod L) a/(L:ℝ))^2)*f (S (0 : ZMod L) a)))
  rw [eq]
  field_simp

end
end C183Inference
