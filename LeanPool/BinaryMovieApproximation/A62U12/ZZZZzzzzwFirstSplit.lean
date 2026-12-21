/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzvCanonicalLower

/-! Supports the binary-movie formalization, beginning with `escapeK`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
/-- Exit-time density to state `e` after evolving for time `s` inside the chosen region. -/
def escapeK (s : ℝ) (x : Inside d) (e : X) :=
  ∑ j : Inside d,liveK C d s x j*(if d e then 0 else C.rate j e)
theorem escape_cont (x : Inside d) (e : X) : Continuous (fun s => escapeK C d s x e) :=
  continuous_finsetSum _ fun j _ => (live_cont C d x j).mul continuous_const
theorem escape_nn {s : ℝ} (hs : 0 ≤ s) (x : Inside d) (e : X) : 0≤escapeK C d s x e :=
  Finset.sum_nonneg fun j _ => mul_nonneg (killed_kernel_nonneg
    (priorPass C d) hs x j) (by split <;> first | exact le_rfl | exact C.nonneg ..)
theorem escape_pay (w : X → ℝ) (s : ℝ) (x : Inside d) :
    exitD C d w s x=∑ e,escapeK C d s x e*w e := by
  unfold escapeK exitD;simp only [Finset.sum_mul];rw [Finset.sum_comm]
theorem escape_same (s : ℝ) (x : Inside d) (e : X) (h : d e = true) :
    escapeK C d s x e=0 := by simp [escapeK,h]
/-- Expected terminal observable under the full rival propagator started from `j`. -/
def walk (w : X → ℝ) (t : ℝ) (j : X) := ∑ e,propM (generatorQ C) t j e*w e
theorem walk_cont (w : X → ℝ) (j : X) : Continuous (fun t => walk C w t j) :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _ |>.comp ((continuous_apply _).comp
    (continuous_prop _))).mul continuous_const
theorem walk_zero (w : X → ℝ) (j : X) :
    walk C w 0 j=w j := by simp [walk,propM,Matrix.one_apply,ite_mul]
theorem walk_nn {w : X → ℝ} (hw : ∀ j, 0 ≤ w j) {t : ℝ} (ht : 0 ≤ t) (j : X) : 0≤walk C w t j :=
  Finset.sum_nonneg fun e _ => mul_nonneg ((native_flow C t ht j).1 e) (hw e)
theorem walk_deriv (w : X → ℝ) (t : ℝ) (j : X) :
    HasDerivAt (fun s => walk C w s j) ((∑ e,C.rate j e*walk C w t e)-exits C j*walk C w t
      j) t := by
  have der:=hasDerivAt_exp_smul_const' (generatorQ C) t
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun (e:X) _ => (hasDerivAt_pi.mp
    (hasDerivAt_pi.mp der j) e).mul_const (w e))
  change HasDerivAt (fun s => walk C w s j) (∑ e,(generatorQ C*propM
    (generatorQ C) t) j e*w e) t at h
  convert h using 1
  simp only [walk,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,generator_entry,sub_mul,
    Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc]
  rw [Finset.sum_comm]
omit [DecidableEq X] in
theorem split_rate (j : Inside d) (w : X → ℝ) :
    (∑ e : X,C.rate j e*w e)=(∑ i : Inside d,C.rate j i*w i)+outPay C d w j := by
  classical
  rw [←palette_sum d (fun e => C.rate j e*w e)];simp [outPay,ite_mul]
theorem splice_deriv (w : X → ℝ) (a t s : ℝ) (x : Inside d) :
    HasDerivAt (fun r => ∑ j : Inside d,liveK C d (r-a) x j*walk C w (t-r) j)
    (-(∑ e,escapeK C d (s-a) x e*walk C w (t-s) e)) s := by
  let P:=pointPass C d x
  have left (j : Inside d) := (age_forward P (s-a) j).comp s ((hasDerivAt_id s).sub_const a)
  have right (j : Inside d) := (walk_deriv C w (t-s) j).comp s ((hasDerivAt_id s).const_sub t)
  simp only [P,point_age,Function.comp_def,id_eq,mul_one,mul_neg] at left right
  have der:=HasDerivAt.fun_sum (u:=Finset.univ) (fun (j:Inside d) _ => (left j).mul (right j))
  convert der using 1
  have lp (j : Inside d) : loss (pointPass C d x) j=exits C j := color_loss ..
  simp only [lp]
  simp only [pointPass,colorPassage,mul_neg]
  rw [←escape_pay,exitD_pay,←Finset.sum_neg_distrib]
  simp_rw [split_rate C d]
  simp only [sub_mul,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub,mul_add,
    neg_sub,Finset.mul_sum,mul_assoc]
  have eq : (∑ j : Inside d,∑ i : Inside d,liveK C d (s-a) x i*(C.rate i j*walk C w (t-s) j)) =
    ∑ i : Inside d,∑ j : Inside d, liveK C d (s-a) x i*(C.rate i j*walk C w
      (t-s) j) := Finset.sum_comm
  rw [eq];simp only [Finset.sum_neg_distrib];ring
/-- Finite-dimensional first-color-exit variation of constants. The terminal reward
is arbitrary and may encode any remaining finite sequence of frames. -/
theorem splice_interval (w : X → ℝ) (a t : ℝ) (x : Inside d) :
    walk C w (t-a) x = (∑ j : Inside d,liveK C d (t-a) x j*w j)+
    ∫ s in a..t,∑ e,escapeK C d (s-a) x e*walk C w (t-s) e := by
  have cont : Continuous (fun s => ∑ e,escapeK C d (s-a) x e*walk C w (t-s) e) :=
    continuous_finsetSum _ fun e _ => ((escape_cont C d x e).comp
      (continuous_id.sub continuous_const)).mul
      ((walk_cont C w e).comp (continuous_const.sub continuous_id))
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=t) (fun s _ => splice_deriv C d
    w a t s x) (cont.neg.intervalIntegrable ..)
  simp only [intervalIntegral.integral_neg,sub_self,walk_zero] at eq
  have z (j : Inside d): liveK C d 0 x j=if x=j then 1 else 0 := by
    simp [liveK,propM,Matrix.one_apply]
  simp only [z,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at eq
  linarith

end A62U12.Ideal
