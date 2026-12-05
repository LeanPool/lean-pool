/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Domino
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact summation of the original six-bond vertical-domino activities.
This is the first local contribution, not the full Gibbs pressure. -/

@[expose] public section

noncomputable section
namespace C183Dipole
variable {L : ℕ} [NeZero L]

open Classical Finset C183X in
/-- The multiplier relating the summed vertical domino activity difference to the current. -/
def quantum (β J t : ℝ) : ℝ :=
  2*Real.exp (-12*β*J)*(Real.sinh (8*β*t)-2*Real.sinh (4*β*t))

open Classical Finset C183X in
/-- The signed vertical domino weight difference for the pair at a specified site. -/
def verticalDifference (β J t : ℝ) (a : Mark L) (x y : ZMod L) : ℝ :=
  -2*Real.exp (-12*β*J)*Real.sinh (2*β*(physicalField t a x y+physicalField t a x (y+1)))

open Classical Finset C183X in
omit [NeZero L] in
theorem physical_flux (t : ℝ) (a : Mark L) (x y : ZMod L) :
    physicalField t a x y+physicalField t a x (y+1)=t*(grad a x y+grad a x (y+1)) := by
  unfold physicalField grad
  ring

open Classical Finset C183X in
theorem bare_sinh_score (u : ℝ) (a b c d : Bool) :
    -Real.sinh (u*(spin c+spin d-spin a-spin b))=
      (Real.sinh (4*u)-2*Real.sinh (2*u))*localScore a b c d-
      Real.sinh (2*u)*(spin c+spin d-spin a-spin b)/2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin,localScore,Real.sinh_zero]
  all_goals
    simp only [show u*4=4*u by ring,show u*2=2*u by ring]
  all_goals ring

open Classical Finset C183X in
omit [NeZero L] in
theorem one_activity_algebra (β J t : ℝ) (a : Mark L) (x y : ZMod L) :
    verticalDifference β J t a x y =
      quantum β J t*localScore (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1))-
      Real.exp (-12*β*J)*Real.sinh (4*β*t)*(grad a x y+grad a x (y+1)) := by
  let u := 2*β*t
  let g := grad a x y+grad a x (y+1)
  have eq : (spin (a x y)+spin (a x (y+1))-spin (a (x-1) y)-spin (a (x-1) (y+1)))=g := by
    unfold g grad
    ring
  have h := bare_sinh_score u (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1))
  rw [eq] at h
  unfold verticalDifference quantum
  rw [physical_flux,show 2*β*(t*(grad a x y+grad a x (y+1)))=u*g by unfold u g;ring]
  have hs := congrArg (fun z : ℝ=>2*Real.exp (-12*β*J)*z) h
  change 2*Real.exp (-12*β*J)*(-Real.sinh (u*g))=_ at hs
  rw [show 4*u=8*β*t by unfold u;ring,show 2*u=4*β*t by unfold u;ring] at hs
  convert hs using 1 <;> unfold g <;> ring

open Classical Finset C183X in
theorem exact_domino_quantum (β J t : ℝ) (a : Mark L) :
    (∑ x,∑ y,verticalDifference β J t a x y)=quantum β J t*verticalCurrent a := by
  have q : (∑ x,∑ y,(grad a x y+grad a x (y+1)))=0 := by
    rw [sum_comm]
    simp only [sum_add_distrib,horizontal_telescopes,add_zero,sum_const_zero]
  simp_rw [one_activity_algebra]
  simp only [sum_sub_distrib,←mul_sum,mul_assoc,verticalCurrent,q,mul_zero,sub_zero]

open Classical Finset C183X in
theorem quantum_positive {β J t : ℝ} (b : 0 < β) (s : 0 < t) : 0<quantum β J t := by
  let x := 4*β*t
  have x0 : 0<x := by unfold x;positivity
  have sh : 0<Real.sinh x := Real.sinh_pos_iff.mpr x0
  have ch : 1<Real.cosh x := Real.one_lt_cosh.mpr x0.ne'
  have h : Real.sinh (8*β*t)-2*Real.sinh (4*β*t)=
      2*Real.sinh x*(Real.cosh x-1) := by
    rw [show 8*β*t=x+x by unfold x;ring,Real.sinh_add]
    change Real.sinh x*Real.cosh x+Real.cosh x*Real.sinh x-2*Real.sinh x=_
    ring
  unfold quantum
  rw [h]
  exact mul_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr ch))

end C183Dipole
