/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierBinomialApproximation
public import Mathlib.Data.Int.Lemmas

/-! # Calibrated polynomial approximation of floored powers -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierNearUnitCalibration
open FourierBinomialApproximation FourierNearUnitExpansion
open Polynomial.Chebyshev MeasureTheory FourierMeasureTransfer
open scoped BigOperators

theorem exp_const (z : ℂ) : ExpBound (fun _=>z) ‖z‖ := by
  simpa using exp_scale (fun _=>1) 1 z exp_one

theorem exp_sub (F G : ℝ → ℂ) (B C : ℝ) (hF : ExpBound F B) (hG : ExpBound G C) :
    ExpBound (fun x=>F x-G x) (B+C) := by
  have h:=exp_add F (fun x=>(-1:ℂ)*G x) B (‖(-1:ℂ)‖*C) hF
    (exp_scale G C (-1) hG)
  simpa [sub_eq_add_neg] using h

theorem exp_finset_sum {ι : Type*} (I : Finset ι)
    (F : ι → ℝ → ℂ) (B : ι → ℝ) (hF : ∀ i ∈ I, ExpBound (F i) (B i)) :
    ExpBound (fun x=>∑ i∈I,F i x) (∑ i∈I,B i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using exp_const 0
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact exp_add _ _ _ _ (hF i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)))

/-- The Chebyshev polynomial of degree `n` evaluated at `2 w x - 1`, as a complex number. -/
def chebEval (n : ℤ) (w : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((T ℝ n).eval (2*w x-1):ℝ):ℂ)

theorem cheb_eval_exp (w : ℝ → ℝ) (hW : ExpBound (fun x => (w x : ℂ)) 1) (n : ℕ) :
    ExpBound (chebEval (n:ℤ) w) (7^n) := by
  have hStep : ExpBound (fun x=>(2*w x-1:ℝ)) 3:=by
    have h2:=exp_scale (fun x=>(w x:ℂ)) 1 2 hW
    have h3:=exp_sub _ _ _ _ h2 exp_one
    simpa only [Complex.norm_ofNat,mul_one,show (2:ℝ)+1=3 by
        norm_num,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one]
            using h3
  induction n using Nat.twoStepInduction with
  | zero =>
    have he : chebEval (0:ℤ) w=(fun _=>1):=by funext x;simp [chebEval,T_zero]
    change ExpBound (chebEval 0 w) (7^0)
    rw [he,pow_zero]
    exact exp_one
  | one =>
    have h:=exp_mono _ _ 7 (by norm_num : (3:ℝ)≤7) hStep
    have he : chebEval (1:ℤ) w=(fun x=>((2*w x-1:ℝ):ℂ)):=by funext x;simp [chebEval,T_one]
    rw [Int.natCast_one,he,pow_one]
    exact h
  | more n h0 h1 =>
    have hprod:=exp_mul _ _ _ _ hStep h1
    have hscale:=exp_scale _ _ 2 hprod
    have hdiff:=exp_sub _ _ _ _ hscale h0
    have hEq : chebEval ((n+2:ℕ):ℤ) w=
        fun x=>2*((2*w x-1:ℝ):ℂ)*chebEval ((n+1:ℕ):ℤ) w x-chebEval (n:ℤ) w x:=by
      funext x
      unfold chebEval
      push_cast
      rw [T_add_two]
      simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    rw [hEq]
    have hBound : ‖(2:ℂ)‖*(3*7^(n+1))+7^n≤(7:ℝ)^(n+2):=by
      rw [Complex.norm_ofNat]
      ring_nf
      nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤7) n]
    apply exp_mono _ _ _ hBound
    simpa only [mul_assoc] using hdiff

theorem cheb_eval_exp_int (w : ℝ → ℝ) (hW : ExpBound (fun x => (w x : ℂ)) 1) (n : ℤ) :
    ExpBound (chebEval n w) (7^n.natAbs) := by
  rcases Int.natAbs_eq n with h|h
  · have he : chebEval n w=chebEval (n.natAbs:ℤ) w:=congrArg (fun j=>chebEval j w) h
    rw [he]
    exact cheb_eval_exp w hW _
  · have he : chebEval n w=chebEval (n.natAbs:ℤ) w:=by
      funext x
      unfold chebEval
      conv_lhs => rw [h,T_neg]
    rw [he]
    exact cheb_eval_exp w hW _

theorem coeff_abs_le (a ρ : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ℕ) : |coeff a ρ i|≤1 := by
  unfold coeff
  rw [abs_mul,abs_of_nonneg (pow_nonneg hρ _)]
  exact (mul_le_mul (real_choose_bound a ha ha1 i) (pow_le_one₀ hρ hρ1) (pow_nonneg hρ _)
      (by norm_num : 0≤(1:ℝ))).trans_eq (by norm_num)

theorem chebApprox_exp (w : ℝ → ℝ) (hW : ExpBound (fun x => (w x : ℂ)) 1)
    (a ρ : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    ExpBound (fun x=>(chebApprox a ρ n (w x):ℂ)) ((n:ℝ)^2*7^n) := by
  have hterm (i j : ℕ) (hi : i∈Finset.range n) (hj : j∈Finset.range n) :
      ExpBound (fun x=>((coeff a ρ i*coeff a ρ j:ℝ):ℂ)*chebEval ((i:ℤ)-(j:ℤ)) w x) (7^n):=by
    have h:=exp_scale _ _ ((coeff a ρ i*coeff a ρ j:ℝ):ℂ)
      (cheb_eval_exp_int w hW ((i:ℤ)-(j:ℤ)))
    apply exp_mono _ _ _ _ h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have hb : |coeff a ρ i| * |coeff a ρ j|≤1:=
      (mul_le_mul (coeff_abs_le a ρ ha ha1 hρ hρ1 i) (coeff_abs_le a ρ ha ha1 hρ hρ1 j)
        (abs_nonneg _) (by norm_num : 0≤(1:ℝ))).trans_eq (by norm_num)
    have hn := Int.natAbs_coe_sub_coe_le_of_le (Finset.mem_range.mp hi).le
        (Finset.mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by
      rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num : 1≤(7:ℝ)) hn)
  have hsum:=exp_finset_sum (Finset.range n)
    (fun i x=>∑ j∈Finset.range n,((coeff a ρ i*coeff a ρ j:ℝ):ℂ)*chebEval ((i:ℤ)-(j:ℤ)) w x)
    (fun _=>∑ _∈Finset.range n,(7:ℝ)^n)
    (fun i hi=>exp_finset_sum (Finset.range n) _ _ (fun j hj=>hterm i j hi hj))
  have hsum' : ExpBound (fun x=>∑ i∈Finset.range n,∑ j∈Finset.range n,
      ((coeff a ρ i*coeff a ρ j:ℝ):ℂ)*chebEval ((i:ℤ)-(j:ℤ)) w x) ((n:ℝ)^2*7^n):=by
    simpa [pow_two,mul_assoc] using hsum
  let d : ℝ:=(((1+ρ)^a)^2)⁻¹
  have hd0 : 0≤d:=by unfold d; positivity
  have hd1 : d≤1:=by
    have h:=Real.one_le_rpow (by linarith : 1≤1+ρ) ha
    unfold d
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hscale:=exp_scale _ _ (d:ℂ) hsum'
  have hEq : (fun x=>(chebApprox a ρ n (w x):ℂ))=
      fun x=>(d:ℂ)*(∑ i∈Finset.range n,∑ j∈Finset.range n,
        ((coeff a ρ i*coeff a ρ j:ℝ):ℂ)*chebEval ((i:ℤ)-(j:ℤ)) w x):=by
    funext x
    unfold chebApprox chebEval d
    push_cast
    rw [div_eq_mul_inv,mul_comm]
  rw [hEq]
  apply exp_mono _ _ _ _ hscale
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd0]
  exact (mul_le_mul_of_nonneg_right hd1 (by positivity)).trans_eq (one_mul _)

open FourierSmoothFloor FourierSmoothSelfCharge FourierSmoothGate FourierMeasureGates
    FourierReverseGates

/-- The approximation degree `⌈100 / √(m8delta M) * log (2M)⌉`. -/
def approxDegree (M : ℝ) : ℕ := ⌈100/Real.sqrt (m8delta M)*Real.log (2*M)⌉₊

theorem approx_delta_data (M : ℝ) (hM : 1 ≤ M) :
    0<m8delta M ∧ m8delta M≤1 ∧ Real.sqrt (m8delta M)=1/(10^6*M^2) := by
  have hm : 0<M:=by linarith
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  refine ⟨hd,?_,?_⟩
  · unfold m8delta
    apply (div_le_one (by positivity)).mpr
    have hpow : 1≤M^4:=one_le_pow₀ hM
    nlinarith
  · unfold m8delta
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp

theorem approx_degree_bound (M : ℝ) (hM : 1 ≤ M) :
    1≤approxDegree M ∧ (approxDegree M:ℝ)≤10^9*M^2*Real.log (2*M) := by
  have hm : 0<M:=by linarith
  have hd:=approx_delta_data M hM
  have hl : 1/2≤Real.log (2*M):=by
    have h :=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hle :=Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤2*M)
    norm_num at h
    linarith
  have hN : 0<100/Real.sqrt (m8delta M)*Real.log (2*M):=by
    exact mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 hd.1)) (by linarith)
  have hLow := hN.trans_le (Nat.le_ceil (100/Real.sqrt (m8delta M)*Real.log (2*M)))
  have hUp := (Nat.ceil_lt_add_one hN.le).le
  unfold approxDegree
  refine ⟨by exact_mod_cast hLow,?_⟩
  rw [hd.2.2] at hUp ⊢
  have he : 100/(1/(10^6*M^2))*Real.log (2*M)=(10^8:ℝ)*M^2*Real.log (2*M):=by field_simp;ring
  rw [he] at hUp ⊢
  have hM2 : 1≤M^2:=one_le_pow₀ hM
  nlinarith [mul_le_mul_of_nonneg_right hM2 (by linarith : 0≤Real.log (2*M))]

theorem approx_tail_small (M : ℝ) (hM : 1 ≤ M) :
    rho (m8delta M)^(approxDegree M)/(1-rho (m8delta M))≤1/(10^6*M^2) := by
  let δ:=m8delta M
  let d:=Real.sqrt δ
  let r:=rho δ
  let n:=approxDegree M
  have hm : 0<M:=by linarith
  have hd:=approx_delta_data M hM
  have hdpos : 0<d:=Real.sqrt_pos.2 hd.1
  have hr:=rho_bounds δ hd.1 hd.2.1
  have hRe : r≤Real.exp (-d/2):=by
    have h1:=Real.add_one_le_exp (-d/2)
    linarith [hr.2.2]
  have hpow : r^n≤Real.exp (-(n:ℝ)*d/2):=by
    have hp:=pow_le_pow_left₀ hr.1 hRe n
    rw [←Real.exp_natCast_mul] at hp
    convert hp using 2;ring
  have hN : 100/d*Real.log (2*M)≤(n:ℝ):=Nat.le_ceil _
  have hN' : 100*Real.log (2*M)≤(n:ℝ)*d:=by
    have h :=mul_le_mul_of_nonneg_right hN hdpos.le
    have he : 100/d*Real.log (2*M)*d=100*Real.log (2*M):=by field_simp
    rw [he] at h
    exact h
  have hExp : r^n≤((2*M)^50)⁻¹:=by
    apply hpow.trans
    have hh : Real.exp (-(n:ℝ)*d/2)≤Real.exp (-(50:ℝ)*Real.log (2*M)):=Real.exp_le_exp.mpr
        (by linarith)
    have he : Real.exp (-(50:ℝ)*Real.log (2*M))=((2*M)^50)⁻¹:=by
      rw [neg_mul,Real.exp_neg,show (50:ℝ)*Real.log (2*M)=Real.log ((2*M)^50) by
          rw [Real.log_pow];norm_num,
        Real.exp_log (by positivity)]
    simpa only [he] using hh
  have hden : 0<1-r:=by linarith [hr.2.1]
  have hFirst : r^n/(1-r)≤((2*M)^50)⁻¹/(d/2):=
    (div_le_div_of_nonneg_right hExp hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hr.2.2)
  change r^n/(1-r)≤1/(10^6*M^2)
  apply hFirst.trans
  have he : d=1/(10^6*M^2):=hd.2.2
  rw [he]
  have hP : M^4≤M^50:=pow_le_pow_right₀ hM (by norm_num)
  have hC : (2*10^12:ℝ)*M^4≤(2*M)^50:=by
    rw [mul_pow]
    exact mul_le_mul (by norm_num) hP (by positivity) (by norm_num)
  field_simp
  nlinarith [one_le_pow₀ hM (n:=46)]

/-- The Chebyshev approximation of the power `a`, shifted so that its value at `1` equals one. -/
def calibratedApprox (M a x : ℝ) : ℝ :=
  chebApprox a (rho (m8delta M)) (approxDegree M) x+
    1-chebApprox a (rho (m8delta M)) (approxDegree M) 1

theorem calibrated_approx_one (M a : ℝ) : calibratedApprox M a 1=1 := by
  unfold calibratedApprox
  ring

theorem calibrated_approx_error (M a : ℝ) (hM : 1 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |calibratedApprox M a x-((m8delta M+x)/(1+m8delta M))^a|≤6/(10^6*M^2) := by
  let δ:=m8delta M
  let n:=approxDegree M
  let η:=1/(10^6*M^2)
  have hd:=approx_delta_data M hM
  have htail:=approx_tail_small M hM
  have hη1 : η≤1:=by
    unfold η
    apply (div_le_one (by positivity)).mpr
    nlinarith [one_le_pow₀ hM (n:=2)]
  have hE :=chebApprox_error a δ n ha ha1 hd.1 hd.2.1 (htail.trans hη1) x hx hx1
  have h1 :=chebApprox_error a δ n ha ha1 hd.1 hd.2.1 (htail.trans hη1) 1 zero_le_one le_rfl
  have hOne : ((δ+1)/(1+δ))^a=1:=by
    rw [show δ+1=1+δ by ring,div_self (by linarith [hd.1] : 1+δ≠0),Real.one_rpow]
  rw [hOne] at h1
  unfold calibratedApprox
  change |chebApprox a (rho δ) n x+1-chebApprox a (rho δ) n 1-((δ+x)/(1+δ))^a|≤_
  have he : chebApprox a (rho δ) n x+1-chebApprox a (rho δ) n 1-((δ+x)/(1+δ))^a=
      (chebApprox a (rho δ) n x-((δ+x)/(1+δ))^a)-(chebApprox a (rho δ) n 1-1):=by ring
  rw [he]
  -- Use the two actual errors, not a qualitative approximation assumption.
  calc
    _ ≤ |chebApprox a (rho δ) n x-((δ+x)/(1+δ))^a|+
      |chebApprox a (rho δ) n 1-1|:=abs_sub _ _
    _≤_:=by
      have hA:=hE.trans (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ)≤3))
      have hB:=h1.trans (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ)≤3))
      calc
        _≤3*(1/(10^6*M^2))+3*(1/(10^6*M^2)):=add_le_add hA hB
        _=_:=by ring

theorem approx_budget_exp (M : ℝ) (hM : 1 ≤ M) :
    ((approxDegree M:ℝ)^2*7^(approxDegree M)+1)≤Real.exp ((10^12:ℝ)*M^2*Real.log (2*M)) := by
  let n:=approxDegree M
  have hn := approx_degree_bound M hM
  have hn2 : (n:ℝ)≤2^n:=by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have hk : (1:ℝ)≤2^k:=one_le_pow₀ (by norm_num)
      linarith
  have hsq : (n:ℝ)^2≤(2:ℝ)^(2*n):=by
    rw [mul_comm, pow_mul]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hn2
  have hU : (n:ℝ)^2*7^n≤(28:ℝ)^n:=by
    calc
      _≤(2:ℝ)^(2*n)*7^n:=mul_le_mul_of_nonneg_right hsq (by positivity)
      _=_:=by rw [pow_mul,←mul_pow];norm_num
  have h1 : (1:ℝ)≤28^n:=one_le_pow₀ (by norm_num)
  have hn1 : 1≤n:=hn.1
  have h2 : (2:ℝ)≤2^n:=by
    convert pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) hn1 using 1;norm_num
  calc
    _≤2*28^n:=by linarith
    _≤(2:ℝ)^n*28^n:=mul_le_mul_of_nonneg_right h2 (by positivity)
    _=(56:ℝ)^n:=by rw [←mul_pow];norm_num
    _≤(Real.exp 56)^n:=pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (56:ℝ)]) n
    _=Real.exp ((n:ℝ)*56):=(Real.exp_natCast_mul n 56).symm
    _≤_:=Real.exp_le_exp.mpr (by
      have h:=mul_le_mul_of_nonneg_right hn.2 (by norm_num : (0:ℝ)≤56)
      have hm : 0≤M^2*Real.log (2*M):=mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
      nlinarith)

theorem calibrated_approx_exp (M a : ℝ) (hM : 1 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (w : ℝ → ℝ) (hW : ExpBound (fun x => (w x : ℂ)) 1) :
    ExpBound (fun x=>(calibratedApprox M a (w x):ℂ))
      (Real.exp ((10^12:ℝ)*M^2*Real.log (2*M))) := by
  let δ:=m8delta M
  let n:=approxDegree M
  let r:=rho δ
  have hd:=approx_delta_data M hM
  have hr:=rho_bounds δ hd.1 hd.2.1
  have hExp:=chebApprox_exp w hW a r ha ha1 hr.1 hr.2.1.le n
  let z : ℂ:=((1-chebApprox a r n 1:ℝ):ℂ)
  have hz : ‖z‖≤1:=by
    have htail:=approx_tail_small M hM
    have hη : 1/(10^6*M^2)≤1/3:=by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [one_le_pow₀ hM (n:=2)]
    have h:=chebApprox_error a δ n ha ha1 hd.1 hd.2.1 (htail.trans (hη.trans (by norm_num))) 1
        zero_le_one le_rfl
    have heq : ((δ+1)/(1+δ))^a=1:=by
      rw [show δ+1=1+δ by ring,div_self (by linarith [hd.1] : 1+δ≠0),Real.one_rpow]
    rw [heq] at h
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact h.trans (by linarith [htail.trans hη])
  have hh:=exp_add _ _ _ _ hExp (exp_const z)
  have heq : (fun x=>(calibratedApprox M a (w x):ℂ))=
      fun x=>(chebApprox a r n (w x):ℂ)+z:=by
    funext x
    unfold calibratedApprox z
    push_cast
    ring
  rw [heq]
  have hh' := exp_mono _ _ ((n:ℝ)^2*7^n+1) (add_le_add (le_refl _) hz) hh
  exact exp_mono _ _ _ (approx_budget_exp M hM) hh'

/-- The normalized floored power `((m8delta M + x) / (1 + m8delta M)) ^ a`. -/
def floorPower (M a x : ℝ) : ℝ := ((m8delta M+x)/(1+m8delta M))^a

theorem floorPower_bounds (M a x : ℝ) (hM : 1 ≤ M) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0≤floorPower M a x ∧ floorPower M a x≤1 := by
  have hd:=approx_delta_data M hM
  have hp : 0≤(m8delta M+x)/(1+m8delta M):=div_nonneg (add_nonneg hd.1.le hx) (by linarith [hd.1])
  have hb : (m8delta M+x)/(1+m8delta M)≤1:=(div_le_one (by linarith [hd.1])).mpr (by linarith)
  exact ⟨Real.rpow_nonneg hp _,Real.rpow_le_one hp hb ha⟩

theorem floorPower_measurable (M a : ℝ) (w : ℝ → ℝ) (hm : Measurable w) :
    Measurable (fun x=>floorPower M a (w x)) := by
  unfold floorPower
  fun_prop

theorem calibrated_approx_measurable (M a : ℝ) (w : ℝ → ℝ) (hm : Measurable w) :
    Measurable (fun x=>calibratedApprox M a (w x)) := by
  unfold calibratedApprox chebApprox
  have harg : Measurable (fun x=>2*w x-1):=by fun_prop
  have hE (i j : ℕ) : Measurable (fun x=>(T ℝ ((i:ℤ)-(j:ℤ))).eval (2*w x-1)):=
    (Polynomial.continuous _).measurable.comp harg
  have hsum : Measurable (fun x=>∑ i ∈ Finset.range (approxDegree M),
      ∑ j ∈ Finset.range (approxDegree M),
        coeff a (rho (m8delta M)) i * coeff a (rho (m8delta M)) j *
          Polynomial.eval (2*w x-1) (T ℝ ((i:ℤ)-(j:ℤ)))):=
    Finset.measurable_sum _
        (fun i _=>Finset.measurable_sum _ (fun j _=>measurable_const.mul (hE i j)))
  exact (hsum.div_const _ |>.add measurable_const).sub measurable_const

theorem robust_two_comparison (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ)
    (M ω a b : ℝ) (U w v : ℝ → ℝ)
    (hM : 1 ≤ M) (hω : 0 ≤ ω) (hω1 : ω ≤ Real.exp (-(3 * 10 ^ 12 : ℝ) * M ^ 2 * Real.log (2 * M)))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hNear : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ ω)
    (hUm : Measurable U) (hwm : Measurable w) (hvm : Measurable v)
    (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hv0 : v 0 = 1)
    (hUE : ExpBound (fun x => (U x : ℂ)) 1) (hwE : ExpBound (fun x => (w x : ℂ)) 1)
    (hvE : ExpBound (fun x => (v x : ℂ)) 1) :
    ‖pairComparison ν θ (fun x=>((U x * floorPower M a (w x) * floorPower M b (v x):ℝ):ℂ))-1‖
      ≤1/1000 := by
  let A:=10^12*M^2*Real.log (2*M)
  let η:=6/(10^6*M^2)
  let F : ℝ→ℂ:=fun x=>((U x * floorPower M a (w x) * floorPower M b (v x):ℝ):ℂ)
  let G : ℝ→ℂ:=fun x=>((U x * calibratedApprox M a (w x) * calibratedApprox M b (v x):ℝ):ℂ)
  have hmp : 0<M:=by linarith
  have hη : 0≤η:=by unfold η;positivity
  have hη1 : η≤1:=by
    unfold η
    apply (div_le_one (by positivity)).mpr
    nlinarith [one_le_pow₀ hM (n:=2)]
  have hF (x : ℝ):‖F x‖≤1:=by
    have h1:=floorPower_bounds M a (w x) hM ha (hw x).1 (hw x).2
    have h2:=floorPower_bounds M b (v x) hM hb (hv x).1 (hv x).2
    unfold F
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (mul_nonneg (hU x).1 h1.1) h2.1)]
    exact (mul_le_mul (mul_le_mul (hU x).2 h1.2 h1.1 (by norm_num)) h2.2 h2.1
        (by norm_num)).trans_eq (by ring)
  have hErr (x : ℝ) :
      |calibratedApprox M a (w x)-floorPower M a (w x)|≤η ∧
      |calibratedApprox M b (v x)-floorPower M b (v x)|≤η:=
    ⟨calibrated_approx_error M a hM ha ha1 (w x) (hw x).1 (hw x).2,
      calibrated_approx_error M b hM hb hb1 (v x) (hv x).1 (hv x).2⟩
  have hApp (x : ℝ) :
      |calibratedApprox M a (w x)|≤1+η ∧ |calibratedApprox M b (v x)|≤1+η:=by
    have h1:=floorPower_bounds M a (w x) hM ha (hw x).1 (hw x).2
    have h2:=floorPower_bounds M b (v x) hM hb (hv x).1 (hv x).2
    have hh:=hErr x
    constructor
    · have h :=abs_le.mp hh.1
      exact abs_le.mpr ⟨by linarith [h1.1,hη],by linarith [h1.2]⟩
    · have h :=abs_le.mp hh.2
      exact abs_le.mpr ⟨by linarith [h2.1,hη],by linarith [h2.2]⟩
  have hG (x : ℝ):‖G x‖≤(1+η)^2:=by
    unfold G
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hU x).1]
    have hh:=hApp x
    exact (mul_le_mul (mul_le_mul (hU x).2 hh.1 (abs_nonneg _) (by norm_num))
      hh.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hFG (x : ℝ):‖F x-G x‖≤3*η:=by
    have h1:=floorPower_bounds M a (w x) hM ha (hw x).1 (hw x).2
    have h2:=floorPower_bounds M b (v x) hM hb (hv x).1 (hv x).2
    let f:=floorPower M a (w x)
    let g:=floorPower M b (v x)
    let p:=calibratedApprox M a (w x)
    let q:=calibratedApprox M b (v x)
    let u:=U x
    have hE:=hErr x
    have hA:=hApp x
    change |p-f|≤η ∧ |q-g|≤η at hE
    change |p|≤1+η ∧ |q|≤1+η at hA
    have hf : 0≤f ∧ f≤1:=h1
    have hg : 0≤g ∧ g≤1:=h2
    have hu : 0≤u ∧ u≤1:=hU x
    change ‖((u*f*g:ℝ):ℂ)-((u*p*q:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      show u*f*g-u*p*q=u*((f-p)*g+p*(g-q)) by ring,abs_mul,abs_of_nonneg hu.1]
    calc
      _≤u*(|(f-p)*g|+|p*(g-q)|):=mul_le_mul_of_nonneg_left (abs_add_le _ _) hu.1
      _≤1*(η*1+(1+η)*η):=by
        rw [abs_mul,abs_mul,abs_sub_comm f p,abs_sub_comm g q,abs_of_nonneg hg.1]
        exact mul_le_mul hu.2
          (add_le_add (mul_le_mul hE.1 hg.2 hg.1 hη)
              (mul_le_mul hA.1 hE.2 (abs_nonneg _) (by positivity)))
          (add_nonneg (mul_nonneg (abs_nonneg _) hg.1) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (by norm_num)
      _≤_:=by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hFm : Measurable F:=Complex.continuous_ofReal.measurable.comp
    ((hUm.mul (floorPower_measurable M a w hwm)).mul (floorPower_measurable M b v hvm))
  have hGm : Measurable G:=Complex.continuous_ofReal.measurable.comp
    ((hUm.mul (calibrated_approx_measurable M a w hwm)).mul
        (calibrated_approx_measurable M b v hvm))
  have hG0 : G 0=1:=by simp [G,hU0,hw0,hv0,calibrated_approx_one]
  have h1E:=calibrated_approx_exp M a hM ha ha1 w hwE
  have h2E:=calibrated_approx_exp M b hM hb hb1 v hvE
  have hGE : ExpBound G (Real.exp (2*A)):=by
    have h:=exp_mul _ _ _ _ (exp_mul _ _ _ _ hUE h1E) h2E
    have he : (1*Real.exp A)*Real.exp A=Real.exp (2*A):=by rw [one_mul,←Real.exp_add];congr 1;ring
    change ExpBound (fun x=>(U x:ℂ)*(calibratedApprox M a (w x):ℂ)*(calibratedApprox M b (v x):ℂ))
      ((1*Real.exp A)*Real.exp A) at h
    rw [he] at h
    simpa [G] using h
  have hl : 1/2≤Real.log (2*M):=by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hh' :=Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤2*M)
    norm_num at hh
    linarith
  have hA : (5*10^11:ℝ)≤A:=by
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hM (n:=2)) (by linarith : 0≤Real.log (2*M))]
  have hω' : ω≤Real.exp (-3*A):=by
    have he : -3*A=-(3*10^12:ℝ)*M^2*Real.log (2*M):=by unfold A;ring
    rwa [he]
  have hωle : ω≤1:=hω'.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hComp:=comparison_from_approximation ν θ F G 1 ((1+η)^2) (Real.exp (2*A)) M (3*η) ω
    (by positivity) hω hωle hν hθm hθ hFm hGm hF hG hFG hG0 hNear hGE
  have hωTerm : 3*ω*Real.exp (2*A)≤1/10000:=by
    calc
      _≤3*Real.exp (-3*A)*Real.exp (2*A):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω' (by norm_num)) (Real.exp_pos _).le
      _=3*Real.exp (-A):=by rw [mul_assoc,←Real.exp_add];congr 2;ring
      _≤3/(1+A):=by
        rw [Real.exp_neg]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (Real.exp_pos A) (by linarith : 0<1+A)).mpr
                (by linarith [Real.add_one_le_exp A])) (by norm_num)
      _≤_:=by apply (div_le_iff₀ (by linarith)).mpr;linarith
  have hErrTerm : M^2*(3*η)=18/10^6:=by unfold η;field_simp;norm_num
  rw [hErrTerm] at hComp
  exact hComp.trans (by linarith)

theorem robust_pair_test_two (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (t : ℝ)
    (M ω r q : ℝ) (U w z : ℝ → ℝ)
    (hM : 1 ≤ M) (hω : 0 ≤ ω) (hω1 : ω ≤ Real.exp (-(3 * 10 ^ 12 : ℝ) * M ^ 2 * Real.log (2 * M)))
    (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hNear : ∀ s, |‖maskedFourier ν θ (fun _ => 1) s‖ - 1| ≤ ω)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hUE : ExpBound (fun x => (U x : ℂ)) 1) (hwE : ExpBound (fun x => (w x : ℂ)) 1)
    (hzE : ExpBound (fun x => (z x : ℂ)) 1) :
    ‖pairTest ν θ t (fun xy=>U (difference xy)*smoothPow w (m8delta M) (min r 1) (difference xy)*
      smoothPow z (m8delta M) (min q 1) (difference xy))-1‖≤1/1000 := by
  let θ' := fun x=>θ x*χ t x
  have hθ'm : Measurable θ':=hθm.mul (χ_measurable _)
  have hθ' (x : ℝ):‖θ' x‖≤1:=by
    change ‖θ x*χ t x‖≤1
    rw [norm_mul,χ_norm,mul_one]
    exact hθ x
  have hNear' (s : ℝ) : |‖maskedFourier ν θ' (fun _=>1) s‖-1|≤ω:=by
    have he : maskedFourier ν θ' (fun _=>1) s=maskedFourier ν θ (fun _=>1) (t+s):=by
      unfold maskedFourier θ'
      congr 1
      funext x
      rw [χ_add_time]
      ring
    rw [he]
    exact hNear _
  have ha : 0≤min r 1:=le_min hr zero_le_one
  have hb : 0≤min q 1:=le_min hq zero_le_one
  have hComp:=robust_two_comparison ν θ' M ω (min r 1) (min q 1) U w z hM hω hω1
    ha (min_le_right _ _) hb (min_le_right _ _) hν hθ'm hθ' hNear'
    hUm hwm hzm hU hw hz hU0 hw0 hz0 hUE hwE hzE
  have he : pairTest ν θ t
      (fun xy=>U (difference xy)*smoothPow w (m8delta M) (min r 1) (difference xy)*
      smoothPow z (m8delta M) (min q 1) (difference xy))=
      pairComparison ν θ'
          (fun x=>((U x*floorPower M (min r 1) (w x)*floorPower M (min q 1) (z x):ℝ):ℂ)):=by
    unfold pairTest pairComparison pairWeight θ' floorPower smoothPow smoothBase regularize
    congr 1
    funext xy
    have ht : χ t (difference xy)=χ t xy.1*(starRingEnd ℂ) (χ t xy.2):=χ_sub _ _ _
    rw [ht]
    simp only [map_mul,add_comm (w (difference xy)) (m8delta M),add_comm (z (difference xy))
        (m8delta M)]
    push_cast
    ring
  rw [he]
  exact hComp


end FourierNearUnitCalibration

end
end FourierBank
