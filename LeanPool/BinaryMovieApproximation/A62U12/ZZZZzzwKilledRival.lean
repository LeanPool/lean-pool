/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzztDeterministicHorizon

/-! Supports the binary-movie formalization, beginning with `Passage`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
/-- Finite transient color sector with labelled exit edges. The entrance
row can be an intensity, not an artificially normalized probability. -/
structure Passage (B E : Type*) [Fintype B] [Fintype E] where
  /-- Transition rates between internal passage states. -/
  q : B→B→ℝ
  /-- Rates of leaving each internal state through the specified exit label. -/
  out : B→E→ℝ
  /-- Initial mass assigned to each internal passage state. -/
  a : B→ℝ
  q0 : ∀ i j,0≤q i j
  out0 : ∀ i e,0≤out i e
  a0 : ∀ i,0≤a i
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Total outgoing rate from internal and exit transitions combined. -/
def loss (i : B) := (∑ j,P.q i j)+∑ e,P.out i e
/-- Internal subgenerator with the full escape rate subtracted on the diagonal. -/
def killedQ : Mat B := fun i j => P.q i j-(if i=j then loss P i else 0)
/-- Unnormalized row of surviving state masses after propagation to age `t`. -/
def ageRow (t : ℝ) (i : B) := ∑ j,P.a j*propM (killedQ P) t j i
theorem positive_exponential (M : Mat B) (m : ∀ i j, 0 ≤ M i j) :
    ∀ i j,0≤exp M i j := by
  have powpos (n : ℕ) (i j : B) : 0≤(M^n) i j := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply];split <;> norm_num
    | succ n ih => rw [pow_succ];exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (m k j)
  intro i j
  have hs := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) M) i) j
  exact hs.tsum_eq ▸ (tsum_nonneg fun n => mul_nonneg (by positivity) (powpos n i j))
theorem age_nonneg (t : ℝ) (ht : 0 ≤ t) (i : B) : 0≤ageRow P t i := by
  let d := ∑ i,loss P i
  have pn (i : B) : 0≤loss P i := add_nonneg (Finset.sum_nonneg fun j _ => P.q0 i
    j) (Finset.sum_nonneg fun e _ => P.out0 i e)
  have upper (i : B) : loss P i≤d := Finset.single_le_sum (s:=Finset.univ) (fun i _ => pn
    i) (Finset.mem_univ i)
  let M : Mat B := killedQ P+d • 1
  have pos (i j : B) : 0≤(t • M) i j := by
    apply mul_nonneg ht
    by_cases h : i=j
    · subst j;simp [M,killedQ];linarith [upper i,P.q0 i i]
    · simp [M,killedQ,h,P.q0]
  have eq : t • killedQ P=t • M+(-(t*d)) • 1 := by simp [M,smul_add,smul_smul]
  unfold ageRow propM;rw [eq,exp_shift]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (P.a0 j) (mul_nonneg (Real.exp_pos _).le
    (positive_exponential _ pos j i))
theorem age_forward (t : ℝ) (i : B) :
    HasDerivAt (fun t => ageRow P t i) ((∑ j,ageRow P t j*P.q j i)-ageRow P t i*loss P i) t := by
  have d := hasDerivAt_exp_smul_const (killedQ P) t
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun (j:B) _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp d j) i).const_mul (P.a j))
  change HasDerivAt (fun t => ageRow P t i) _ t at h
  convert h using 1
  simp only [Matrix.mul_apply,killedQ,ageRow,propM,Finset.sum_mul,Finset.mul_sum,mul_sub,
    Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_assoc]
  rw [Finset.sum_comm (f := fun j k => P.a k * (_ * P.q j i))]
  rfl
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Literal B excursion of an arbitrary finite competitor, including distinct
exit destinations; the entrance intensity is supplied by the past gate. -/
def colorPassage (C : Rival X) (b : X → Bool) (a : {i // b i=true } → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Passage {i // b i=true} X where
  q i j := C.rate i j
  out i e := if b e then 0 else C.rate i e
  a := a
  q0 i j := C.nonneg i j
  out0 i e := by split <;> first | exact le_rfl | exact C.nonneg i e
  a0 := ha
end A62U12.Ideal
