/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Exact finite independent binary bounded differences. Eliminate one
coordinate at a time with the checked two-point Hoeffding lemma; the
resulting conditional average still has the remaining coordinate widths.
No product martingale or concentration statement is assumed. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory unitInterval
namespace C183Gradient

open scoped Classical in
/-- A two-point average with probability `p` assigned to the true outcome. -/
def bitAvg (p : I) (z₁ z₀ : ℝ) : ℝ :=
  (p:ℝ)*z₁+(1-(p:ℝ))*z₀

open scoped Classical in
theorem bitAvg_mono (p : I) {x x' y y' : ℝ} (a : x ≤ x') (b : y ≤ y') :
    bitAvg p x y≤bitAvg p x' y' := by
  exact add_le_add (mul_le_mul_of_nonneg_left a p.property.1)
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p.property.2))

open scoped Classical in
theorem bitAvg_same (p : I) (c : ℝ) : bitAvg p c c=c := by unfold bitAvg; ring
open scoped Classical in
theorem bitAvg_mul_left (p : I) (a b c : ℝ) :
    bitAvg p (c*a) (c*b)=c*bitAvg p a b := by unfold bitAvg; ring

open scoped Classical in
theorem bitAvg_diff_bound (p : I) {a b a' b' c : ℝ}
    (h₁ : |a - a'| ≤ c) (h₀ : |b - b'| ≤ c) :
    |bitAvg p a b-bitAvg p a' b'|≤c := by
  have p0 := p.property.1
  have p1 : 0≤1-(p:ℝ) := sub_nonneg.mpr p.property.2
  have eq : bitAvg p a b-bitAvg p a' b' =
      (p:ℝ)*(a-a')+(1-(p:ℝ))*(b-b') := by unfold bitAvg; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg p0,abs_of_nonneg p1]
  calc
    _ ≤ (p:ℝ)*c+(1-(p:ℝ))*c := add_le_add (mul_le_mul_of_nonneg_left h₁ p0)
      (mul_le_mul_of_nonneg_left h₀ p1)
    _ = _ := by ring

open scoped Classical in
theorem two_point_hoeffding (p : I) (a b c t : ℝ) (h : |a - b| ≤ c) :
    bitAvg p (Real.exp (t*(a-bitAvg p a b))) (Real.exp (t*(b-bitAvg p a b)))≤
      Real.exp (t^2*c^2/8) := by
  let X : Bool→ℝ := fun s=>if s then a else b
  let μ := bernoulliMeasure true false p
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hr : ∀ᵐ s ∂μ, X s∈Set.Icc (min a b) (max a b) := by
    apply Filter.Eventually.of_forall
    intro s
    cases s <;> simp [X]
  have expbound := (hasSubgaussianMGF_of_mem_Icc hm hr).mgf_le t
  have m : (∫ x, X x ∂μ)=bitAvg p a b := by
    simp [μ,integral_bernoulliMeasure,X,smul_eq_mul,bitAvg]
  rw [mgf,m] at expbound
  change (∫ s,Real.exp (t*(X s-bitAvg p a b)) ∂bernoulliMeasure true false p)≤_ at expbound
  rw [integral_bernoulliMeasure] at expbound
  simp only [X,Bool.false_eq_true,ite_false,ite_true,smul_eq_mul] at expbound
  apply expbound.trans
  rw [Real.exp_le_exp]
  have q : max a b-min a b=|a-b| := by
    rcases le_total a b with e|e
    · rw [max_eq_right e,min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
      ring
    · rw [max_eq_left e,min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
  have n : 0≤|a-b| := abs_nonneg _
  have sq := pow_le_pow_left₀ n h 2
  push_cast
  rw [Real.norm_eq_abs,q,abs_abs]
  nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg t)]

open scoped Classical in
/-- The recursively computed expectation under independent Bernoulli coordinates. -/
def bitExpect : (n : ℕ) → (Fin n→I) → ((Fin n→Bool)→ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n+1, p, f => bitExpect n (fun i=>p i.succ)
    (fun a=>bitAvg (p 0) (f (Fin.cons true a)) (f (Fin.cons false a)))

open scoped Classical in
theorem bitExpect_mono (n : ℕ) (p : Fin n → I) {f g : (Fin n → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : bitExpect n p f≤bitExpect n p g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    apply ih
    intro a
    exact bitAvg_mono _ (h _) (h _)

open scoped Classical in
theorem bitExpect_mul_left (n : ℕ) (p : Fin n → I) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    bitExpect n p (fun a=>c*f a)=c*bitExpect n p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitExpect,bitAvg_mul_left,ih]

open scoped Classical in
theorem bitExpect_const (n : ℕ) (p : Fin n → I) (c : ℝ) :
    bitExpect n p (fun _=>c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bitExpect,bitAvg_same,ih]

open scoped Classical in
theorem exact_product_laplace (n : ℕ) (p : Fin n → I) (F : (Fin n → Bool) → ℝ)
    (c : Fin n → ℝ) (t : ℝ)
    (osc : ∀ (i : Fin n) (a : Fin n → Bool),
      |F (Function.update a i true) - F (Function.update a i false)| ≤ c i) :
    bitExpect n p (fun a=>Real.exp (t*(F a-bitExpect n p F)))≤
      Real.exp (t^2*(∑ i,c i^2)/8) := by
  induction n with
  | zero =>
    change Real.exp (t*(F Fin.elim0-F Fin.elim0))≤_
    simp
  | succ n ih =>
    let p' : Fin n→I := fun i=>p i.succ
    let G (a : Fin n→Bool) := bitAvg (p 0) (F (Fin.cons true a)) (F (Fin.cons false a))
    let μ := bitExpect n p' G
    let d := Real.exp (t^2*c 0^2/8)
    have e : bitExpect (n+1) p F=μ := rfl
    have step (a : Fin n→Bool) :
        bitAvg (p 0) (Real.exp (t*(F (Fin.cons true a)-μ)))
            (Real.exp (t*(F (Fin.cons false a)-μ)))≤d*Real.exp (t*(G a-μ)) := by
      have sc := osc (0:Fin (n+1)) (Fin.cons false a)
      rw [Fin.update_cons_zero,Fin.update_cons_zero] at sc
      have h := two_point_hoeffding (p 0) _ _ _ t sc
      have e' (z : ℝ) : Real.exp (t*(z-μ))=Real.exp (t*(G a-μ))*Real.exp (t*(z-G a)) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [e' (F (Fin.cons true a)),e' (F (Fin.cons false a)),bitAvg_mul_left]
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have osc' (i : Fin n) (a : Fin n→Bool) :
        |G (Function.update a i true)-G (Function.update a i false)|≤c i.succ := by
      unfold G
      apply bitAvg_diff_bound <;> simpa only [Fin.cons_update] using osc i.succ _
    rw [e]
    change bitExpect n p' (fun a=>bitAvg (p 0) _ _)≤_
    calc
      _ ≤ bitExpect n p' (fun a=>d*Real.exp (t*(G a-μ))) := bitExpect_mono n p' step
      _ = d*bitExpect n p' (fun a=>Real.exp (t*(G a-μ))) := bitExpect_mul_left _ _ _ _
      _ ≤ d*Real.exp (t^2*(∑ i : Fin n,(c i.succ)^2)/8) :=
        mul_le_mul_of_nonneg_left (ih p' G (fun i=>c i.succ) osc') (Real.exp_pos _).le
      _ = _ := by
        rw [Fin.sum_univ_succ]
        unfold d
        rw [←Real.exp_add]
        congr 1
        ring

open scoped Classical in
/-- The product-law probability of a specified binary word. -/
def binaryWordMass {n : ℕ} (p : Fin n → I) (a : Fin n → Bool) : ℝ :=
  ∏ i,if a i then (p i:ℝ) else 1-(p i:ℝ)

open scoped Classical in
theorem bitExpect_actual_product (n : ℕ) (p : Fin n → I) (F : (Fin n → Bool) → ℝ) :
    bitExpect n p F=∑ a : Fin n→Bool,binaryWordMass p a*F a := by
  classical
  induction n with
  | zero =>
    simp only [bitExpect, binaryWordMass, univ_eq_empty, prod_empty, one_mul,
      univ_unique, sum_singleton]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    rw [bitExpect,ih]
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>Bool)
    rw [←e.sum_comp (fun a=>binaryWordMass p a*F a),Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    change binaryWordMass (fun i=>p i.succ) a*bitAvg (p 0) (F (Fin.cons true a))
      (F (Fin.cons false a))=
      binaryWordMass p (Fin.cons true a)*F (Fin.cons true a)+
        binaryWordMass p (Fin.cons false a)*F (Fin.cons false a)
    simp [binaryWordMass,Fin.prod_univ_succ,bitAvg]; ring

open scoped Classical in
theorem bitExpect_add (n : ℕ) (p : Fin n → I) (f g : (Fin n → Bool) → ℝ) :
    bitExpect n p (fun a=>f a+g a)=bitExpect n p f+bitExpect n p g := by
  simp only [bitExpect_actual_product,mul_add,sum_add_distrib]

open scoped Classical in
/-- The probability of an event in the finite Bernoulli product law. -/
def eventMass {n : ℕ} (p : Fin n → I) (P : (Fin n → Bool) → Prop) : ℝ :=
  bitExpect n p (fun a=>if P a then 1 else 0)

open scoped Classical in
theorem actual_binary_upper_tail (n : ℕ) (p : Fin n → I) (F : (Fin n → Bool) → ℝ)
    (c : Fin n → ℝ) {z M : ℝ} (z0 : 0 ≤ z) (M0 : 0 < M) (hM : (∑ i, c i ^ 2) ≤ M)
    (h : ∀ (i : Fin n) (a : Fin n → Bool),
      |F (Function.update a i true) - F (Function.update a i false)| ≤ c i) :
    eventMass p (fun a=>z≤F a-bitExpect n p F)≤Real.exp (-2*z^2/M) := by
  let μ := bitExpect n p F
  let t := 4*z/M
  have t0 : 0≤t := by positivity
  have point (a : Fin n→Bool) : (if z≤F a-μ then (1:ℝ) else 0)≤
      Real.exp (-(t*z))*Real.exp (t*(F a-μ)) := by
    split_ifs with u
    · rw [←Real.exp_add,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left u t0])
    · positivity
  have est := exact_product_laplace n p F c t h
  unfold eventMass
  calc
    _ ≤ bitExpect n p (fun a=>Real.exp (-(t*z))*Real.exp (t*(F a-μ))) :=
      bitExpect_mono n p point
    _ = Real.exp (-(t*z))*bitExpect n p (fun a=>Real.exp (t*(F a-μ))) := bitExpect_mul_left _ _ _ _
    _ ≤ Real.exp (-(t*z))*Real.exp (t^2*(∑ i,c i^2)/8) :=
      mul_le_mul_of_nonneg_left est (Real.exp_pos _).le
    _ ≤ Real.exp (-(t*z))*Real.exp (t^2*M/8) := by
      gcongr
    _ = Real.exp (-2*z^2/M) := by
      rw [←Real.exp_add]
      congr 1
      dsimp [t]
      field_simp; ring

open scoped Classical in
theorem actual_binary_two_sided_tail (n : ℕ) (p : Fin n → I) (F : (Fin n → Bool) → ℝ)
    (c : Fin n → ℝ) {z M : ℝ} (z0 : 0 ≤ z) (M0 : 0 < M) (hM : (∑ i, c i ^ 2) ≤ M)
    (h : ∀ (i : Fin n) (a : Fin n → Bool),
      |F (Function.update a i true) - F (Function.update a i false)| ≤ c i) :
    eventMass p (fun a=>z≤|F a-bitExpect n p F|)≤2*Real.exp (-2*z^2/M) := by
  let μ := bitExpect n p F
  have minus : bitExpect n p (fun a=>-F a)= -μ := by
    simpa [μ] using bitExpect_mul_left n p F (-1)
  have hn (i : Fin n) (a : Fin n→Bool) :
      |(-F (Function.update a i true))-(-F (Function.update a i false))|≤c i := by
    rw [show (-F (Function.update a i true))-(-F (Function.update a i false))=
      F (Function.update a i false)-F (Function.update a i true) by ring,abs_sub_comm]
    exact h i a
  have A := actual_binary_upper_tail n p F c z0 M0 hM h
  have B := actual_binary_upper_tail n p (fun a=>-F a) c z0 M0 hM hn
  have point (a : Fin n→Bool) : (if z≤|F a-μ| then (1:ℝ) else 0)≤
      (if z≤F a-μ then 1 else 0)+(if z≤ -F a-bitExpect n p (fun a=>-F a) then 1 else 0) := by
    have bit0 (P : Prop) : 0≤(if P then (1:ℝ) else 0) := by split <;> positivity
    by_cases k : 0≤F a-μ
    · rw [abs_of_nonneg k]
      exact le_add_of_nonneg_right (bit0 _)
    · rw [abs_of_nonpos (le_of_lt (not_le.mp k)),minus]
      rw [show -F a-(-μ)=-(F a-μ) by ring]
      exact le_add_of_nonneg_left (bit0 _)
  unfold eventMass at *
  calc
    _ ≤ bitExpect n p (fun a=>(if z≤F a-μ then 1 else 0)+
        (if z≤ -F a-bitExpect n p (fun a=>-F a) then 1 else 0)) := bitExpect_mono n p point
    _ ≤ 2*Real.exp (-2*z^2/M) := by
      rw [bitExpect_add,two_mul]
      exact add_le_add A B

end C183Gradient
