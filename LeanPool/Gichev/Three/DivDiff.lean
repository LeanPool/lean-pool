/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Polar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-!
# Divided differences and evaluation at a root
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

/-- The polynomial divided difference at `r`, extended at `r` by the derivative of `p`. -/
def sec (p : ℝ[X]) (r : ℝ) : ℝ[X] :=
  Classical.choose (X_sub_C_dvd_sub_C_eval (p:=p) (a:=r))
lemma sec_eq (p : ℝ[X]) (r : ℝ) :
    p - C (p.eval r) = (X - C r) * sec p r :=
  Classical.choose_spec (X_sub_C_dvd_sub_C_eval (p:=p) (a:=r))

lemma diff (p : ℝ[X]) (r t : ℝ) :
    p.eval t = p.eval r + (t - r) * (sec p r).eval t := by
  have H := congrArg (eval t) (sec_eq p r)
  simp at H
  linear_combination H
lemma sec_deriv (p : ℝ[X]) (r : ℝ) : p.derivative =
    sec p r + (X - C r) * (sec p r).derivative := by
  simpa using congrArg (⇑(derivative (R:=ℝ))) (sec_eq p r)

@[simp] lemma sec_at (p : ℝ[X]) (r : ℝ) :
    (sec p r).eval r = p.derivative.eval r := by
  rw [sec_deriv p r]
  simp
lemma sec2_at (p : ℝ[X]) (r : ℝ) :
    (sec (sec p r) r).eval r = p.derivative.derivative.eval r / 2 := by
  have H := congrArg (eval r) (congrArg (⇑(derivative (R:=ℝ))) (sec_deriv p r))
  simp [derivative_mul] at H
  rw [sec_at];linarith
@[fun_prop] lemma cont_eval {A : Type} [TopologicalSpace A] (p : ℝ[X])
    {t : A → ℝ} (h : Continuous t) : Continuous (fun x => p.eval (t x)) :=
  (continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt).comp h
end SplitRoots
