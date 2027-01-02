/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Chord

/-! # High elements -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

variable {I : Type} [Fintype I]
open Real (exp)

open scoped Classical in
/-- Valuation at least a (in the sense of a norm bound). -/
def High (a : ℝ) {A : Type*} [Norm A] (x : A) := ‖x‖ ≤ exp (-a)

namespace High
variable {A : Type*} [NormedCommRing A] {x y : A} {a b : ℝ}

open scoped Classical in
lemma zero : High a (0 : A) := by simpa [High] using (Real.exp_pos _).le

open scoped Classical in
lemma weaken (hx : High a x) (le : b ≤ a) : High b x :=
  le_trans hx (Real.exp_le_exp.mpr (neg_le_neg le))

open scoped Classical in
lemma neg (hx : High a x) : High a (-x) := by simpa [High]

open scoped Classical in
lemma mul (hx : High a x) (hy : High b y) : High (a+b) (x*y) := by
  rw [High,neg_add,Real.exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

variable [IsUltrametricDist A]

open scoped Classical in
lemma add (hx : High a x) (hy : High a y) : High a (x+y) :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

open scoped Classical in
lemma sub (hx : High a x) (hy : High a y) : High a (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

open scoped Classical in
lemma undo (h : High a (x - y)) (hx : High a x) : High a y := by simpa using hx.sub h

open scoped Classical in
lemma redo (h : High a (x - y)) (hy : High a y) : High a x := by simpa using h.add hy

open scoped Classical in
omit [Fintype I] in
lemma sum {x : I → A} {s : Finset I} (h : ∀ i ∈ s, High a (x i)) :
    High a (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | cons _ _ _ ih =>
    simp only [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons]
    exact h.1.add (ih h.2)

open scoped Classical in
lemma relative {x y : I → A} (unit : ∀ i, High 0 (x i)) (u : ∀ i, High 0 (y i))
    (diff : ∀ i, High a (x i - y i)) (e : I → I → Prop) :
    High a (chord e x - chord e y) := by
  rw [chord,chord,←Finset.sum_sub_distrib]
  refine sum fun ⟨i,j⟩ _ => ?_
  rw [show x i*x j - y i*y j = (x i-y i)*x j + y i*(x j-y j) by ring]
  exact add (add_zero a ▸ (diff i).mul (unit j)) (zero_add a ▸ (u i).mul (diff j))

end High
end OAI.NumberTheory.EllipticRank.Apex
