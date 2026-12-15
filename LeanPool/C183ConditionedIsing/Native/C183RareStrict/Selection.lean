/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Local
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Original DRE9 spatial selection on the actual common-bias finite
marked word. In particular unequal observed signs at a pair are not
assumed fixed by a reflection that swaps the positions. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
/-- Pull a mark word back by the torus involution `x ↦ c - x`. -/
def turnWord (c : Site L) (a : Site L → Bool) (x : Site L) : Bool := a (c-x)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
omit [NeZero L] in
private theorem word_switch (c : Site L) :
    Function.Involutive (fun x : Site L=>c-x) := fun _=>sub_sub_cancel ..

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
private theorem reflection_expect (p : I) (c : Site L) (f : (Site L → Bool) → ℝ) :
    expect p (fun a=>f (turnWord c a))=expect p f := by
  let e := (word_switch c).toPerm (fun x=>c-x)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site L=>Bool) e
  have mp : MeasurePreserving E (biasedWords p (Site L)) (biasedWords p (Site L)) :=
    measurePreserving_piCongrLeft (fun _ : Site L=>bernoulliMeasure true false p) e
  have form (a : Site L→Bool) : E a=turnWord c a := by
    funext x
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ : Site L=>Bool) a (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h
  simpa only [←actual_bias_expectation_integral,form] using mp.integral_comp' f

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
private theorem local_score_reversed (a b c d : Bool) :
    localScore d c b a= -localScore a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [localScore]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
theorem actual_vertical_current_space_odd (c : Point L) (a : Mark L) :
    verticalCurrent (reflection c a)= -verticalCurrent a := by
  let f (x y : ZMod L) := localScore (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1))
  let D : Point L := (c.1+1,c.2-1)
  have one (x y : ZMod L) :
      localScore (reflection c a (x-1) y) (reflection c a (x-1) (y+1))
        (reflection c a x y) (reflection c a x (y+1))=
          - f (D.1-x) (D.2-y) := by
    have hx : c.1-(x-1)=D.1-x := by change _ = (c.1+1)-x; abel
    have ex : (D.1-x)-1=c.1-x := by change ((c.1+1)-x)-1 = _; abel
    have ey : c.2-(y+1)=D.2-y := by change _ = (c.2-1)-y; abel
    have fy : (D.2-y)+1=c.2-y := by change ((c.2-1)-y)+1 = _; abel
    simp only [f,reflection,hx,ex,ey,fy]
    exact local_score_reversed _ _ _ _
  change (∑ x,∑ y,localScore (reflection c a (x-1) y) (reflection c a (x-1) (y+1))
    (reflection c a x y) (reflection c a x (y+1)))= -(∑ x,∑ y,f x y)
  simp_rw [one]
  exact (reflect_sum_grid D (fun x y=> -f x y)).trans (by simp only [sum_neg_distrib])

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
theorem actual_empty_remainder_space_odd (c : Site L) (β J t : ℝ) {R : ℕ}
    (r : R ≤ L) (small : 2 * R < L) (a : Site L → Bool) :
    emptyRemainder β J t r (turnWord c a)= -emptyRemainder β J t r a := by
  have e : curryMarks (turnWord c a)=reflection c (curryMarks a) := rfl
  unfold emptyRemainder
  rw [e,actual_empty_log_space_odd c β J t _ r small,actual_vertical_current_space_odd]
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
omit [NeZero L] in
private theorem low_grade_has_reflection (p : I) {S : Finset (Site L)} (h : S.card ≤ 2) :
    ∃ c : Site L,∀ a : Site L→Bool,character p S (turnWord c a)=character p S a := by
  rcases (by omega : S.card=0 ∨ S.card=1 ∨ S.card=2) with z|o|t
  · have zz : S=∅ := Finset.card_eq_zero.mp z
    subst S
    exact ⟨0,fun a=>by simp [character]⟩
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp o
    subst S
    refine ⟨i+i,fun a=>?_⟩
    simp [character,turnWord]
  · obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp t
    subst S
    refine ⟨i+j,fun a=>?_⟩
    have a1 : i+j-i=j := by abel
    have a2 : i+j-j=i := by abel
    have hi : i∉({j}:Finset (Site L)) := by simp [ne]
    simp only [character,Finset.prod_insert hi,Finset.prod_singleton,turnWord,a1,a2]
    exact mul_comm _ _

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole in
/-- The genuine common-bias original empty thermal remainder has exactly
zero weighted coefficients at all grades up to two. -/
theorem actual_remainder_low_grade_zero (p : I) (β J t : ℝ) {R : ℕ}
    (r : R ≤ L) (small : 2 * R < L) (S : Finset (Site L)) (lc : S.card ≤ 2) :
    expect p (fun a=>emptyRemainder β J t r a*character p S a)=0 := by
  obtain ⟨c,hc⟩ := low_grade_has_reflection p lc
  let g (a : Site L→Bool) := emptyRemainder β J t r a*character p S a
  have odd (a : Site L→Bool) : g (turnWord c a)=(-1)*g a := by
    unfold g
    rw [actual_empty_remainder_space_odd c β J t r small,hc]
    ring
  have E := reflection_expect p c g
  simp_rw [odd,expect_const_mul] at E
  change expect p g=0
  linarith only [E]

end C183RareStrict
