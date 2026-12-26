/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Each list is a cycle through private «prefix» vertices. Actual items occur twice, and the
two copies of each reset are indexed by a Boolean. One additional loop per vertex uses
the same two-copy indexing, with separate filler labels. -/

@[expose] public section

namespace TripleLift

/-- The two rows associated with each original fractional bin. -/
abbrev Row (B : ℕ) := Fin B × Bool

/-- A fractional packing represented by full rational rows with exactly two occurrences of each
label. -/
structure Witness (α : Type*) (B : ℕ) where
  /-- The number of occurrences in each row. -/
  length : Row B → ℕ
  /-- The item label at each position of a row. -/
  item : (row : Row B) → Fin (length row) → α
  /-- The rational size of each item label. -/
  size : α → ℚ
  full : ∀ row, ∑ i, size (item row i) = 1
  twice : ∀ a, Nat.card {o : (Σ row, Fin (length row)) // item o.1 o.2 = a} = 2

namespace Witness

variable {α : Type*} {B : ℕ} (w : Witness α B)

/-- A position in a row at which an item occurs. -/
abbrev Occurrence := Σ row : Row B, Fin (w.length row)
/-- A boundary between consecutive positions, including the endpoints of each row. -/
abbrev Vertex := Σ row : Row B, Fin (w.length row + 1)
/-- An item or bin-balancing label with an active or inactive copy. -/
abbrev Job (_ : Witness α B) := (α ⊕ Fin B) × Bool
/-- An edge encoded by its left boundary and a bit choosing the stationary or advancing edge. -/
abbrev Edge := w.Vertex × Bool
/-- The disjoint union of left endpoints, right endpoints, and job labels in the triple
construction. -/
abbrev Target := w.Vertex ⊕ (w.Vertex ⊕ w.Job)

/-- The boundary preceding all items in a row. -/
def start (row : Row B) : w.Vertex := ⟨row, 0⟩
/-- The boundary following all items in a row. -/
def finish (row : Row B) : w.Vertex := ⟨row, Fin.last _⟩
/-- The boundary immediately preceding an occurrence. -/
def before (o : w.Occurrence) : w.Vertex := ⟨o.1, o.2.castSucc⟩
/-- The boundary immediately following an occurrence. -/
def after (o : w.Occurrence) : w.Vertex := ⟨o.1, o.2.succ⟩

/-- Identifies each boundary with the following occurrence or the row's finish. -/
def splitLast : w.Vertex ≃ w.Occurrence ⊕ Row B where
  toFun v :=
    if h : v.2.val < w.length v.1 then Sum.inl ⟨v.1, ⟨v.2.val, h⟩⟩
    else Sum.inr v.1
  invFun := Sum.elim w.before w.finish
  left_inv := by
    rintro ⟨row, v⟩
    change Sum.elim w.before w.finish
      (if h : v.val < w.length row then Sum.inl ⟨row, ⟨v.val, h⟩⟩
       else Sum.inr row) = ⟨row, v⟩
    split
    · rfl
    · rename_i h
      have hv : Fin.last (w.length row) = v := by
        apply Fin.ext
        have := v.isLt
        simp only [Fin.val_last]
        omega
      simp [finish, hv]
  right_inv := by
    rintro (⟨row, i⟩ | row)
    · simp [before, i.isLt]
    · simp [finish]

/-- Identifies each boundary with the preceding occurrence or the row's start. -/
def splitFirst : w.Vertex ≃ w.Occurrence ⊕ Row B where
  toFun v :=
    if h : 0 < v.2.val then Sum.inl
      ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩
    else Sum.inr v.1
  invFun := Sum.elim w.after w.start
  left_inv := by
    rintro ⟨row, v⟩
    change Sum.elim w.after w.start
      (if h : 0 < v.val then Sum.inl
        ⟨row, ⟨v.val - 1, by have := v.isLt; omega⟩⟩
       else Sum.inr row) = ⟨row, v⟩
    split
    · rename_i h
      have hv : (⟨v.val - 1, by have := v.isLt; omega⟩ : Fin (w.length row)).succ = v := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      change (⟨row, _⟩ : w.Vertex) = ⟨row, v⟩
      rw [hv]
    · rename_i h
      have hv : (0 : Fin (w.length row + 1)) = v := by
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
      simp [start, hv]
  right_inv := by
    rintro (⟨row, i⟩ | row)
    · simp [after]
    · simp [start]

/-- Advances a boundary by one occurrence, wrapping from finish to start in the same row. -/
def next : w.Vertex ≃ w.Vertex := w.splitLast.trans w.splitFirst.symm

/-- The original item label of an occurrence. -/
def occurLabel (o : w.Occurrence) : α := w.item o.1 o.2

/-- Indexes the two occurrences of each label by a Boolean. -/
noncomputable def occurBit (a : α) : {o : w.Occurrence // w.occurLabel o = a} ≃ Bool := by
  classical
  have h : Nat.card {o : w.Occurrence // w.occurLabel o = a} = Nat.card Bool := by
    change Nat.card {o : w.Occurrence // w.item o.1 o.2 = a} = Nat.card Bool
    rw [w.twice a, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact Classical.choice (Finite.card_eq.mp h)

/-- Groups occurrences into the fibers of their item labels. -/
def occurSigma : w.Occurrence ≃ Σ a : α, {o : w.Occurrence // w.occurLabel o = a} where
  toFun o := ⟨w.occurLabel o, ⟨o, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨a, ⟨o, rfl⟩⟩; rfl

/-- Identifies occurrences with the two Boolean slots for each original item label. -/
noncomputable def occurSlots : w.Occurrence ≃ α × Bool :=
  w.occurSigma.trans ((Equiv.sigmaCongrRight w.occurBit).trans (Equiv.sigmaEquivProd _ _))

/-- Moves a common Boolean factor outside the disjoint union of item and bin slots. -/
def mergeSlots : (α × Bool) ⊕ (Fin B × Bool) ≃ (α ⊕ Fin B) × Bool where
  toFun := Sum.elim (fun p => (Sum.inl p.1, p.2)) (fun p => (Sum.inr p.1, p.2))
  invFun p := match p.1 with
    | Sum.inl a => Sum.inl (a, p.2)
    | Sum.inr b => Sum.inr (b, p.2)
  left_inv := by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rfl
  right_inv := by rintro ⟨(a | a), b⟩ <;> rfl

/-- Identifies boundaries with item slots and the two finish slots for each bin. -/
noncomputable def slots : w.Vertex ≃ (α ⊕ Fin B) × Bool :=
  w.splitLast.trans ((w.occurSlots.sumCongr (Equiv.refl _)).trans mergeSlots)

/-- The total size of items preceding a boundary in its row. -/
def «prefix» (v : w.Vertex) : ℚ :=
  ∑ i : Fin (w.length v.1), if i.val < v.2.val then w.size (w.item v.1 i) else 0

theorem prefix_start (row : Row B) : w.«prefix» (w.start row) = 0 := by
  simp [«prefix», start]

theorem prefix_finish (row : Row B) : w.«prefix» (w.finish row) = 1 := by
  change (∑ i : Fin (w.length row), if i.val < w.length row then w.size (w.item row i) else 0) = 1
  simpa only [Fin.isLt, ite_true] using w.full row

theorem prefix_step (o : w.Occurrence) :
    w.«prefix» (w.after o) - w.«prefix» (w.before o) = w.size (w.occurLabel o) := by
  classical
  rcases o with ⟨row, p⟩
  change (∑ i : Fin (w.length row), if i.val < p.val + 1 then w.size (w.item row i) else 0) -
    (∑ i : Fin (w.length row), if i.val < p.val then w.size (w.item row i) else 0) =
      w.size (w.item row p)
  rw [← Finset.sum_sub_distrib]
  trans ∑ i : Fin (w.length row), if i = p then w.size (w.item row i) else 0
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = p
    · subst i
      simp
    · have h' : i.val ≠ p.val := fun he => h (Fin.ext he)
      by_cases hlt : i.val < p.val
      · have hsucc : i.val < p.val + 1 := by omega
        simp [h, hlt, hsucc]
      · have hsucc : ¬ i.val < p.val + 1 := by omega
        simp [h, hlt, hsucc]
  · simp

/-- The original item size, extended by a balancing value of minus one for each bin label. -/
def baseSize : (α ⊕ Fin B) → ℚ := Sum.elim w.size (fun _ => -1)

/-- Reindexes each edge by its right boundary and its stationary or advancing bit. -/
noncomputable def edgeRight : w.Edge ≃ w.Vertex × Bool where
  toFun e := (if e.2 then w.next e.1 else e.1, e.2)
  invFun e := (if e.2 then w.next.symm e.1 else e.1, e.2)
  left_inv := by rintro ⟨v, (_ | _)⟩ <;> simp
  right_inv := by rintro ⟨v, (_ | _)⟩ <;> simp

/-- Swaps the two Boolean coordinates attached to a label. -/
def swapLast (γ : Type*) : (γ × Bool) × Bool ≃ (γ × Bool) × Bool where
  toFun e := ((e.1.1, e.2), e.1.2)
  invFun e := ((e.1.1, e.2), e.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- Reindexes each edge by its job label and the bit for its item or bin slot. -/
noncomputable def edgeJob : w.Edge ≃ w.Job × Bool :=
  (w.slots.prodCongr (Equiv.refl Bool)).trans (swapLast _)

/-- The left endpoint label in the triple associated with an edge. -/
def left (e : w.Edge) : w.Target := Sum.inl e.1
/-- The right endpoint label in the triple associated with an edge. -/
noncomputable def right (e : w.Edge) : w.Target := Sum.inr (Sum.inl (w.edgeRight e).1)
/-- The job label in the triple associated with an edge. -/
noncomputable def job (e : w.Edge) : w.Target := Sum.inr (Sum.inr (w.edgeJob e).1)

/-- Assigns scores to the three label types, with offsets that cancel in a triple containing one of
each. -/
def score (K : ℚ) : w.Target → ℚ
  | Sum.inl v => -3 * K + w.«prefix» v
  | Sum.inr (Sum.inl v) => K - w.«prefix» v
  | Sum.inr (Sum.inr (j, active)) => 2 * K + if active then w.baseSize j else 0

theorem next_before (o : w.Occurrence) : w.next (w.before o) = w.after o := by
  have ho : w.splitLast (w.before o) = Sum.inl o :=
    w.splitLast.apply_symm_apply (Sum.inl o)
  simp [next, ho, splitFirst, after]

theorem next_finish (row : Row B) : w.next (w.finish row) = w.start row := by
  have hr : w.splitLast (w.finish row) = Sum.inr row :=
    w.splitLast.apply_symm_apply (Sum.inr row)
  simp [next, hr, splitFirst, start]

theorem slots_before (o : w.Occurrence) :
    (w.slots (w.before o)).1 = Sum.inl (w.occurLabel o) := by
  have ho : w.splitLast (w.before o) = Sum.inl o :=
    w.splitLast.apply_symm_apply (Sum.inl o)
  simp [slots, ho, mergeSlots, occurSlots, occurSigma]

theorem slots_finish (row : Row B) :
    (w.slots (w.finish row)).1 = Sum.inr row.1 := by
  have hr : w.splitLast (w.finish row) = Sum.inr row :=
    w.splitLast.apply_symm_apply (Sum.inr row)
  simp [slots, hr, mergeSlots]

theorem splitLast_symm_inl (o : w.Occurrence) : w.splitLast.symm (Sum.inl o) = w.before o := rfl

theorem splitLast_symm_inr (row : Row B) : w.splitLast.symm (Sum.inr row) = w.finish row := rfl

theorem walk_difference (v : w.Vertex) :
    w.«prefix» (w.next v) - w.«prefix» v = w.baseSize (w.slots v).1 := by
  obtain ⟨o | row, rfl⟩ := w.splitLast.symm.surjective v
  · simp only [w.splitLast_symm_inl, w.next_before, w.slots_before, w.prefix_step, baseSize,
      Sum.elim_inl]
  · simp only [w.splitLast_symm_inr, w.next_finish, w.slots_finish, w.prefix_start,
      w.prefix_finish, baseSize, Sum.elim_inr, zero_sub]

theorem triple_zero (K : ℚ) (e : w.Edge) :
    w.score K (w.left e) + w.score K (w.right e) + w.score K (w.job e) = 0 := by
  rcases e with ⟨v, (_ | _)⟩
  · simp [score, left, right, job, edgeRight, edgeJob, swapLast]
    ring
  · simp [score, left, right, job, edgeRight, edgeJob, swapLast]
    have hd := w.walk_difference v
    linarith

/-- The inverse equivalences give a two-element fiber for every coordinate. -/
def fiberTwo {A C : Type*} (e : A ≃ C × Bool) (c : C) :
    {a : A // (e a).1 = c} ≃ Bool where
  toFun a := (e a.val).2
  invFun b := ⟨e.symm (c, b), by simp⟩
  left_inv := by
    intro ⟨a, h⟩
    apply Subtype.ext
    change e.symm (c, (e a).2) = a
    rw [← h]
    simp
  right_inv := by
    intro b
    change (e (e.symm (c, b))).2 = b
    simp

/-- Identifies a fiber with the corresponding fiber after composing with an injection. -/
def subtypeInjEquiv {A C D : Type*} (f : A → C) (inj : C → D)
    (h : Function.Injective inj) (c : C) :
    {a : A // inj (f a) = inj c} ≃ {a : A // f a = c} where
  toFun x := ⟨x.val, h x.property⟩
  invFun x := ⟨x.val, congrArg inj x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_fiberTwo {A C : Type*} (e : A ≃ C × Bool) (c : C) :
    Nat.card {a : A // (e a).1 = c} = 2 :=
  (Nat.card_congr (fiberTwo e c)).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

theorem left_twice (v : w.Vertex) : Nat.card {e : w.Edge // w.left e = Sum.inl v} = 2 := by
  exact (Nat.card_congr (subtypeInjEquiv Prod.fst Sum.inl Sum.inl_injective v)).trans
    (card_fiberTwo (Equiv.refl _) v)

theorem right_twice (v : w.Vertex) :
    Nat.card {e : w.Edge // w.right e = Sum.inr (Sum.inl v)} = 2 := by
  exact (Nat.card_congr (subtypeInjEquiv (fun e => (w.edgeRight e).1)
    (fun x => Sum.inr (Sum.inl x)) (Sum.inr_injective.comp Sum.inl_injective) v)).trans
    (card_fiberTwo w.edgeRight v)

theorem job_twice (j : w.Job) :
    Nat.card {e : w.Edge // w.job e = Sum.inr (Sum.inr j)} = 2 := by
  exact (Nat.card_congr (subtypeInjEquiv (fun e => (w.edgeJob e).1)
    (fun x => Sum.inr (Sum.inr x)) (Sum.inr_injective.comp Sum.inr_injective) j)).trans
    (card_fiberTwo w.edgeJob j)

theorem card_job [Fintype α] : Fintype.card w.Job = Fintype.card w.Vertex :=
  (Fintype.card_congr w.slots).symm

theorem card_target [Fintype α] :
    Fintype.card w.Target = 3 * Fintype.card w.Vertex := by
  have h : Fintype.card w.Vertex = Fintype.card w.Job := Fintype.card_congr w.slots
  simp only [Target, Fintype.card_sum]
  omega

/-- Every edge has zero score and three distinct labels. Each label occurs twice in the
family, so assigning weight 1/2 to each member gives a fractional perfect cover. -/
theorem cover [Fintype α] (K : ℚ) :
    (∀ e, w.left e ≠ w.right e ∧ w.left e ≠ w.job e ∧ w.right e ≠ w.job e) ∧
    (∀ e, w.score K (w.left e) + w.score K (w.right e) + w.score K (w.job e) = 0) ∧
    (∀ x : w.Target,
      Nat.card {e : w.Edge // w.left e = x ∨ w.right e = x ∨ w.job e = x} = 2) ∧
    Fintype.card w.Target = 3 * Fintype.card w.Vertex := by
  refine ⟨?_, w.triple_zero K, ?_, w.card_target⟩
  · intro e
    simp [left, right, job]
  · rintro (v | (v | j))
    · let equiv : {e : w.Edge // w.left e = Sum.inl v ∨
          w.right e = Sum.inl v ∨ w.job e = Sum.inl v} ≃
          {e : w.Edge // w.left e = Sum.inl v} :=
        Equiv.subtypeEquivRight (by intro e; simp [right, job])
      exact (Nat.card_congr equiv).trans (w.left_twice v)
    · let equiv : {e : w.Edge // w.left e = Sum.inr (Sum.inl v) ∨
          w.right e = Sum.inr (Sum.inl v) ∨ w.job e = Sum.inr (Sum.inl v)} ≃
          {e : w.Edge // w.right e = Sum.inr (Sum.inl v)} :=
        Equiv.subtypeEquivRight (by intro e; simp [left, job])
      exact (Nat.card_congr equiv).trans (w.right_twice v)
    · let equiv : {e : w.Edge // w.left e = Sum.inr (Sum.inr j) ∨
          w.right e = Sum.inr (Sum.inr j) ∨ w.job e = Sum.inr (Sum.inr j)} ≃
          {e : w.Edge // w.job e = Sum.inr (Sum.inr j)} :=
        Equiv.subtypeEquivRight (by intro e; simp [left, right])
      exact (Nat.card_congr equiv).trans (w.job_twice j)

theorem prefix_nonneg (h : ∀ a, 0 ≤ w.size a) (v : w.Vertex) : 0 ≤ w.«prefix» v := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact h _
  · exact le_rfl

theorem prefix_le_one (h : ∀ a, 0 ≤ w.size a) (v : w.Vertex) : w.«prefix» v ≤ 1 := by
  rw [← w.full v.1]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · exact h _

theorem item_le_one (h : ∀ a, 0 ≤ w.size a) (a : α) : w.size a ≤ 1 := by
  let o := (w.occurBit a).symm false
  rw [← o.property]
  rw [← w.full o.val.1]
  exact Finset.single_le_sum (f := fun i => w.size (w.item o.val.1 i))
    (fun i _ => h _) (Finset.mem_univ o.val.2)


end Witness
end TripleLift
