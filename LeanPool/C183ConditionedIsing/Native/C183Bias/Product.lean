/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Exceptional
public import LeanPool.C183ConditionedIsing.Native.LeanPool.C183Review.OrbitTag
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Product expectations and moments for biased site marks. -/

@[expose] public section

namespace C183Bias

open Finset unitInterval C183Gradient C183X
noncomputable section

open scoped Classical in
/-- Spin centered at the exact mean of the original homogeneous biased binary law. -/
def centered (p : I) (b : Bool) : ℝ := spin b - (2*(p : ℝ)-1)

open scoped Classical in
/-- Second moment of a spin centered at the mean of a Bernoulli mark of parameter `p`. -/
def second (p : I) : ℝ := 4*(p:ℝ)*(1-(p:ℝ))

open scoped Classical in
/-- Expectation under the homogeneous product law of the marks on the torus. -/
abbrev expect {L : ℕ} [NeZero L] (p : I) (f : (Site L → Bool) → ℝ) : ℝ :=
  gridExpectation (fun _ => p) f

open scoped Classical in
private theorem tensorNat (n : ℕ) (p : Fin n → I) (f : Fin n → Bool → ℝ) :
    bitExpect n p (fun a => ∏ i, f i (a i)) =
      ∏ i, bitAvg (p i) (f i true) (f i false) := by
  induction n with
  | zero => simp [bitExpect]
  | succ n ih =>
    have eq : (fun a : Fin (n+1) → Bool => ∏ i, f i (a i)) =
        (fun a => f 0 (a 0) * ∏ i : Fin n, f i.succ (a i.succ)) := by
      funext a
      rw [Fin.prod_univ_succ]
    rw [eq, bitExpect,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have av (a : Fin n → Bool) :
        bitAvg (p 0) (f 0 true * ∏ i, f i.succ (a i))
          (f 0 false * ∏ i, f i.succ (a i)) =
        bitAvg (p 0) (f 0 true) (f 0 false) * ∏ i, f i.succ (a i) := by
      unfold bitAvg
      ring
    simp_rw [av,bitExpect_mul_left]
    rw [ih]

open scoped Classical in
private theorem tensor {L : ℕ} [NeZero L] (p : I) (f : Site L → Bool → ℝ) :
    expect p (fun a => ∏ i, f i (a i)) =
      ∏ i, bitAvg p (f i true) (f i false) := by
  unfold expect gridExpectation
  let e := gridIndex L
  have eq (a : Fin (Fintype.card (Site L)) → Bool) :
      (∏ i : Site L, f i (gridWord a i)) = ∏ j, f (e.symm j) (a j) := by
    rw [←e.prod_comp (fun j => f (e.symm j) (a j))]
    simp [gridWord,e]
  simp_rw [eq,tensorNat]
  change (∏ j, bitAvg p (f (e.symm j) true) (f (e.symm j) false)) = _
  exact e.symm.prod_comp (fun i : Site L => bitAvg p (f i true) (f i false))

open scoped Classical in
private theorem avg0 (p : I) : bitAvg p 1 1=1 := bitAvg_same p 1

open scoped Classical in
private theorem avg1 (p : I) : bitAvg p (centered p true) (centered p false)=0 := by
  simp [centered,bitAvg,spin]
  ring

open scoped Classical in
private theorem avg2 (p : I) : bitAvg p ((centered p true)^2) ((centered p false)^2)=second p := by
  simp [centered,bitAvg,spin,second]
  ring

open scoped Classical in
/-- Centered product on an actual finite physical set of distinct torus sites. -/
def character {L : ℕ} (p : I) (s : Finset (Site L)) (a : Site L → Bool) : ℝ :=
  ∏ i ∈ s, centered p (a i)

open scoped Classical in
private theorem characterTotal {L : ℕ} [NeZero L] (p : I) (s : Finset (Site L))
    (a : Site L → Bool) :
    character p s a = ∏ i : Site L, if i∈s then centered p (a i) else 1 := by
  rw [←Finset.prod_filter]
  simp [character]

open scoped Classical in
theorem centered_character_mean {L : ℕ} [NeZero L] (p : I) (s : Finset (Site L)) (ne : s.Nonempty) :
    expect p (character p s) = 0 := by
  change expect p (fun a => character p s a) = 0
  simp_rw [characterTotal]
  rw [tensor p (fun i b => if i∈s then centered p b else 1)]
  obtain ⟨i,hi⟩ := ne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [hi] using avg1 p

open scoped Classical in
theorem centered_character_pair {L : ℕ} [NeZero L] (p : I) (s t : Finset (Site L)) :
    expect p (fun a => character p s a * character p t a) =
      if s=t then second p ^ s.card else 0 := by
  simp_rw [characterTotal,←Finset.prod_mul_distrib]
  rw [tensor p (fun i b => (if i∈s then centered p b else 1)*(if i∈t then centered p b else 1))]
  by_cases h : s=t
  · subst t
    rw [ite_eq_left rfl]
    have e (i : Site L) : bitAvg p
        ((if i∈s then centered p true else 1)*(if i∈s then centered p true else 1))
        ((if i∈s then centered p false else 1)*(if i∈s then centered p false else 1)) =
          if i∈s then second p else 1 := by
      by_cases hi : i∈s
      · simp only [hi,ite_true,←pow_two,avg2]
      · simp only [hi,ite_false,one_mul,avg0]
    simp_rw [e]
    rw [←Finset.prod_filter]
    simp
  · rw [ite_eq_right h]
    have i : ∃ i : Site L, (i∈s ∧ i∉t) ∨ (i∈t ∧ i∉s) := by
      by_contra! n
      apply h
      ext a
      exact ⟨n a |>.1,n a |>.2⟩
    obtain ⟨j,hj⟩ := i
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rcases hj with ⟨a,b⟩ | ⟨a,b⟩
    · simpa [a,b] using avg1 p
    · simpa [a,b] using avg1 p

open scoped Classical in
theorem expect_const_mul {L : ℕ} [NeZero L] (p : I) (r : ℝ) (f : (Site L → Bool) → ℝ) :
    expect p (fun a => r * f a) = r * expect p f :=
  bitExpect_mul_left _ _ _ _

open scoped Classical in
theorem expect_sum {L : ℕ} [NeZero L] (p : I) {ι : Type*} (s : Finset ι)
    (f : ι → (Site L → Bool) → ℝ) :
    expect p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect p (f i) := by
  simp_rw [expect,gridExpectation,bitExpect_actual_product,mul_sum]
  exact sum_comm

end
end C183Bias
