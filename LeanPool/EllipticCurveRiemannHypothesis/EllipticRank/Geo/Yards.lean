/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Bobbin
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Freq

/-! # Share counts, roofs and grounds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open Finset

-- Aux growth
open Lean.Parser.Tactic in
/-- The `rises` tactic: runs `grows` with the given options, terms and unfoldings, wrapped in
`as_aux_lemma`. -/
syntax &"rises" optConfig (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic
macro_rules
| `(tactic| rises $c:optConfig $[[$ts,*]]? $[unfold [$ds,*]]?) =>
  `(tactic| as_aux_lemma => grows $c:optConfig $[[$ts,*]]? $[unfold [$ds,*]]?)

open scoped Classical in
/-- Node subset for seats or hub masks. -/
abbrev Mask (p : Stage) := Node p → Prop

open scoped Classical in
/-- The number of shares whose node lies in the mask `X`, as a real. -/
def shareCount (X : Mask p) : ℝ := Fintype.card {v : Share p // X v.1}

open scoped Classical in
theorem shareCount_nonneg (X : Mask p) : 0 ≤ shareCount X := Nat.cast_nonneg _

open scoped Classical in
theorem shareCount_sum (X : Mask p) :
    shareCount X = ∑ x, yn (X x) * x.s.shares := by
  rw [shareCount, ←sum_yn_card,Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change (∑ _ : Fin x.s.shares, yn (X x)) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

open scoped Classical in
@[simp] theorem shareCount_eq (x : Node p) :
    shareCount (· = x) = x.s.shares := by
  rw [shareCount_sum,sum_eq_single x]
  · simp
  · intro y _ ne; simp [ne]
  · simp

open scoped Classical in
theorem shareCount_large {X : Mask p} {x} (h : X x) :
    (x.s.shares : ℝ) ≤ shareCount X := by
  rw [shareCount_sum]
  apply le_trans _ (single_le_sum (fun _ _ => mul_nonneg (yn_nonneg _) (Nat.cast_nonneg _))
    (mem_univ x))
  simp [h]

open scoped Classical in
/-- Hub indicator. -/
def Slot.house : Slot p → Bool := Sum.elim (fun _ => true) (fun _ => false)

namespace Layer
variable (j : Layer p)

open scoped Classical in
/-- The house slots of layer `j` whose node lies in `X`. -/
def roof (X : Mask p) : Set (Slot p) :=
  {x | x.layer = j ∧ x.house = true ∧ X x.node}

open scoped Classical in
/-- The non-house slots of layer `j` at node `u`. -/
def ground (u : Node p) : Set (Slot p) :=
  {x | x.layer = j ∧ x.house = false ∧ x.node = u}

open scoped Classical in
private theorem count {α : Type} [Fintype α] (s : Set α) :
    (Nat.card s : ℝ) = ∑ x, yn (x ∈ s) := by
  rw [sum_yn_card,Nat.card_eq_fintype_card]

open scoped Classical in
theorem roof_card (X : Mask p) :
    (Nat.card (j.roof X) : ℝ) = j.echo * shareCount X := by
  rw [count,Fintype.sum_sum_type]
  simp only [roof,Set.mem_ofPred,Slot.layer,Slot.fork,Slot.node,Slot.house,Sum.elim_inl,
      Sum.elim_inr,
    Bool.false_eq_true, false_and, and_false,true_and, yn_false, sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,sum_eq_single j]
  · simp [shareCount, sum_yn_card]
  · intro k _ ne; simp [ne]
  · simp

open scoped Classical in
theorem ground_card (x) :
    (Nat.card (j.ground x) : ℝ) = j.echo * p.copies := by
  rw [count,Fintype.sum_sum_type]
  simp only [ground,Set.mem_ofPred,Slot.layer,Slot.fork,Slot.node,Slot.house,Sum.elim_inl,
      Sum.elim_inr,
    Bool.true_eq_false,false_and,and_false,true_and,yn_false,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sigma,sum_eq_single j]
  · have : ∑ y, yn (y = x) = 1 := by
      rw [sum_eq_single x] <;> simp_all
    simp [this]
  · intro k _ ne; simp [ne]
  · simp

open scoped Classical in
theorem width_ratio : j.width = p.dust * p.mesh / p.e.zmin * j.Q := by
  rw [width,Q,W]
  field_simp [show p.e.zmin ≠ 0 by rises]

open scoped Classical in
/-- Common-cell hub group for any mask within a layer. -/
def attic (X : Mask p) : Bobbin p where
  xs := j.roof X
  cell := j.booth
  same := by
    rintro (y|y) ⟨e,h,_⟩
    · exact congrArg Layer.booth e
    · contradiction
  good := j.booth_good
  zero := j.paint_zero
  bound := by change j.Q ≤ _; rises
  width _ := by
    change Close _ j.width (_ * j.Q)
    rw [← j.width_ratio]
    exact (Close.refl (by rises)).widen (by rises)
  many := by
    rintro ⟨x,_,_,h⟩
    rw [roof_card]
    rises [shareCount_large h]

open scoped Classical in
/-- Stage group for a node within a layer. -/
def hall (x : Node p) : Bobbin p where
  xs := j.ground x
  cell := x.s.booth j x.grid
  same := by
    intro y hy
    rcases y with _ | y
    · cases hy.2.1
    · rw [← hy.1,← hy.2.2]
      rfl
  good := x.s.booth_good ..
  zero := x.s.paint_zero
  bound := by change x.s.level j ≤ _; rises
  width _ := by
    change Close _ (x.s.width j) (_ * x.s.level j)
    rw [Shape.level,←mul_assoc,← j.width_ratio]
    exact x.s.width_close j
  many := by
    intro
    rw [ground_card]
    rises

end Layer
end OAI.NumberTheory.EllipticRank.Geo
