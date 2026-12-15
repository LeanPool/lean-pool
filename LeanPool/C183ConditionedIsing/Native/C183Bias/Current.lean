/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Bias.Product
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Domino
public import LeanPool.C183ConditionedIsing.Native.C183Screened.Law
public import LeanPool.C183ConditionedIsing.Native.C183Fair.Plaquette
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The bias-dependent variance and influence of the current. -/

@[expose] public section

namespace C183Bias

open Finset unitInterval C183Gradient C183Fair C183Dipole C183Screened C183X
noncomputable section
variable {L : ℕ} [NeZero L]

open scoped Classical in
private def cube4 (a b c d : ℝ) : ℝ := ((a+b)*c*d-a*b*(c+d))/8

open scoped Classical in
private def localCubic (f : Site L → ℝ) (s : Site L) : ℝ :=
  cube4 (f (s.1-1,s.2)) (f (s.1-1,s.2+1)) (f s) (f (s.1,s.2+1))

open scoped Classical in
omit [NeZero L] in
private theorem as_triples (L3 : 3 ≤ L) (f : Site L → ℝ) (s : Site L) :
    localCubic f s =
      ∑ k : Corner,(cubicSign k/8)*∏ j∈physicalTriple s k, f j := by
  let Q : Finset Corner := {(false,false),(false,true),(true,false),(true,true)}
  have all : univ=Q := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp [Q]
  have e (k : Corner) : (∏ j∈physicalTriple s k, f j) =
      ∏ j∈Q.erase k,f (physicalCorner s j) := by
    dsimp only [physicalTriple]
    rw [prod_image (fun i _ j _ h => true_physical_corner_injective L3 s h),all]
  have e0 : Q.erase (false,false)={(false,true),(true,false),(true,true)} := by decide
  have e1 : Q.erase (false,true)={(false,false),(true,false),(true,true)} := by decide
  have e2 : Q.erase (true,false)={(false,false),(false,true),(true,true)} := by decide
  have e3 : Q.erase (true,true)={(false,false),(false,true),(true,false)} := by decide
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  simp [localCubic,cube4,cubicSign,physicalCorner,e0,e1,e2,e3]
  ring

open scoped Classical in
private theorem centered_sum (f : Site L → ℝ) (m : ℝ) :
    (∑ s : Site L, localCubic (fun i => f i + m) s) = ∑ s : Site L,localCubic f s := by
  let horizontal (s : Site L) := f s * f (s.1,s.2+1)
  let linear (s : Site L) := f s + f (s.1,s.2+1)
  have eq (s : Site L) :
      localCubic (fun i => f i+m) s =
        localCubic f s + (m/4)*(horizontal s-horizontal (s-(1,0))) +
          (m^2/8)*(linear s-linear (s-(1,0))) := by
    simp [localCubic,cube4,horizontal,linear,Prod.sub_def]
    ring
  simp_rw [eq,sum_add_distrib,←mul_sum,sum_sub_distrib,
    translated_sum horizontal (1,0),translated_sum linear (1,0)]
  ring

open scoped Classical in
/-- A signed centered cubic term of the actual vertical current, keyed by omitted corner. -/
def cubicTerm (p : I) (key : Site L × Corner) (w : Site L → Bool) : ℝ :=
  (cubicSign key.2/8)*character p (physicalTriple key.1 key.2) w

open scoped Classical in
/-- Whole-torus cancellation of all lower degrees leaves the sum of the actual centered triples. -/
theorem current_sum_of_centered (L3 : 3 ≤ L) (p : I) (w : Site L → Bool) :
    verticalCurrent (curryMarks w) = ∑ key : Site L×Corner,cubicTerm p key w := by
  rw [actual_vertical_current_is_sum_cubics L3]
  have e (s : Site L) :
      cubicPlaquette s w = localCubic (fun i => centered p (w i)+(2*(p:ℝ)-1)) s := by
    rw [as_triples L3]
    simp only [centered,sub_add_cancel]
    rfl
  simp_rw [e,centered_sum]
  rw [Fintype.sum_prod_type (fun j : Site L×Corner => cubicTerm p j w)]
  exact sum_congr rfl fun s _ => as_triples L3 (fun i => centered p (w i)) s

open scoped Classical in
/-- Every actual centered triple has zero expectation under the native common bias. -/
theorem term_mean (L3 : 3 ≤ L) (p : I) (key : Site L × Corner) :
    expect p (cubicTerm p key) = 0 := by
  have ne : (physicalTriple key.1 key.2).Nonempty := by
    rw [←Finset.card_pos,physical_triple_count_three L3]
    decide
  change expect p (fun a => (cubicSign key.2/8)*character p _ a) = _
  rw [expect_const_mul,centered_character_mean p _ ne,mul_zero]

open scoped Classical in
/-- Exact diagonal second moment and off-diagonal cancellation for labeled physical triples. -/
theorem term_pair (L3 : 3 ≤ L) (p : I) (j k : Site L × Corner) :
    expect p (fun a => cubicTerm p j a*cubicTerm p k a) =
      if j=k then second p^3/64 else 0 := by
  have e (a : Site L → Bool) :
      cubicTerm p j a*cubicTerm p k a =
      (cubicSign j.2/8*(cubicSign k.2/8))*
      (character p (physicalTriple j.1 j.2) a*character p (physicalTriple k.1 k.2) a) := by
    unfold cubicTerm
    ring
  simp_rw [e,expect_const_mul,centered_character_pair]
  by_cases h : j=k
  · subst k
    simp only [physical_triple_count_three L3]
    unfold cubicSign
    cases j.2.1 <;> norm_num <;> ring
  · have ne : physicalTriple j.1 j.2≠physicalTriple k.1 k.2 :=
      fun e => h (true_physical_triple_label_injective L3 e)
    simp [h,ne]

open scoped Classical in
/-- The original DRE9 vertical-domino current, under the native iid Bernoulli
law with a common arbitrary plus probability p, has mean zero and variance
4 L² [p (1-p)]³. The finite square uses wraparound bonds exactly. -/
theorem exact_biased_vertical_current (L3 : 3 ≤ L) (p : I) :
    expect p (fun a : Site L → Bool => verticalCurrent (curryMarks a))=0 ∧
    expect p (fun a : Site L → Bool => (verticalCurrent (curryMarks a))^2)=
      4*(L:ℝ)^2*((p:ℝ)*(1-(p:ℝ)))^3 := by
  simp_rw [current_sum_of_centered L3 p]
  constructor
  · rw [expect_sum]
    simp [term_mean L3]
  · simp_rw [pow_two,sum_mul,mul_sum,expect_sum,term_pair L3]
    have eq (j : Site L×Corner) :
        (∑ k : Site L×Corner, if j=k then second p^3/64 else 0) =
          second p^3/64 := by
      rw [sum_ite_eq]
      simp
    rw [show (∑ j : Site L×Corner, ∑ k : Site L×Corner,
        if j=k then second p^3/64 else 0) =
        ∑ j : Site L×Corner,second p^3/64 by simp_rw [eq]]
    simp [second,Fintype.card_prod,Corner]
    ring

end
end C183Bias
