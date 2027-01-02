/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Canon
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Arr
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Cut

/-! Finite sums of parallel arrows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

open Ob Arr Cut

variable {X Y Z : C.Ob} {f g : ι → C.Arr} {s : Finset ι}
  {U V : C.Cut}

namespace Ob

open scoped Classical in
@[simp] theorem src_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).src = X := rfl
open scoped Classical in
@[simp] theorem tgt_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).tgt = Y := rfl

open scoped Classical in
@[simp] theorem src_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).src = X := rfl
open scoped Classical in
@[simp] theorem tgt_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).tgt = Y := rfl

open scoped Classical in
theorem sum_apply' (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, Y.id (f i (X.id x)) := by
  change (∑ i ∈ s, (Y.id ⊚ f i ⊚ X.id).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

open scoped Classical in
theorem sumAll_apply' [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by rw [sumAll_eq, sum_apply']

open scoped Classical in
@[simp] theorem sum_empty (X Y : C.Ob) (f : ι → C.Arr) :
    X.sum Y ∅ f = X.zero Y :=
  Arr.ext rfl rfl fun x => by simp [sum_apply']

open scoped Classical in
theorem sum_insert' [DecidableEq ι] (X Y : C.Ob) {i : ι} (hi : i ∉ s) (f : ι → C.Arr) :
    X.sum Y (insert i s) f = Y.id ⊚ f i ⊚ X.id + X.sum Y s f :=
  Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (show (Y.id ⊚ f i ⊚ X.id).Par (X.sum Y s f) from ⟨rfl, rfl⟩)]
    simp [sum_apply', Finset.sum_insert hi]

open scoped Classical in
theorem sum_insert [DecidableEq ι] {i : ι} (hi : i ∉ s) (hf : f i :ₒ X ⟶ Y) :
    X.sum Y (insert i s) f = f i + X.sum Y s f := by
  rw [sum_insert' _ _ hi, Arr.comp_id hf.src, Arr.id_comp hf.tgt]

open scoped Classical in
theorem sum_congr (X Y : C.Ob) (h : ∀ i ∈ s, f i = g i) :
    X.sum Y s f = X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', sum_apply']
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

open scoped Classical in
theorem sum_zero (h : ∀ i ∈ s, f i = X.zero Y) :
    X.sum Y s f = X.zero Y :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', zero_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_apply, map_zero]

open scoped Classical in
theorem sum_eq_single {i : ι} (hi : i ∈ s) (hf : f i :ₒ X ⟶ Y)
    (hz : ∀ j ∈ s, j ≠ i → f j = X.zero Y) :
    X.sum Y s f = f i :=
  Arr.ext hf.src.symm hf.tgt.symm fun x => by
    rw [sum_apply', Finset.sum_eq_single_of_mem i hi, apply_id hf.src, id_apply_apply hf.tgt]
    intro j hj h
    rw [hz j hj h, zero_apply, map_zero]

open scoped Classical in
theorem sum_neg (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    X.sum Y s (fun i => -f i) = -X.sum Y s f :=
  Arr.ext rfl rfl fun x => by simp [sum_apply']

open scoped Classical in
theorem sum_add (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i + g i) = X.sum Y s f + X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (by simp), sum_apply', sum_apply', sum_apply', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [Arr.add_apply (hp i hi), map_add]

open scoped Classical in
theorem sum_sub (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i - g i) = X.sum Y s f - X.sum Y s g := by
  change X.sum Y s (fun i => f i + -g i) = _
  rw [sum_add (g := fun i => -g i) X Y hp, sum_neg]; rfl

open scoped Classical in
theorem comp_sum (X : C.Ob) {a : C.Arr} (ha : a :ₒ Y ⟶ Z)
    (s : Finset ι) (f : ι → C.Arr) :
    a ⊚ X.sum Y s f = X.sum Z s fun i => a ⊚ f i :=
  Arr.ext rfl ha.tgt fun x => by simp [sum_apply', ha.src, ha.tgt]

open scoped Classical in
theorem sum_comp (Z : C.Ob) {a : C.Arr} (ha : a :ₒ X ⟶ Y)
    (s : Finset ι) (f : ι → C.Arr) :
    Y.sum Z s f ⊚ a = X.sum Z s fun i => f i ⊚ a :=
  Arr.ext ha.src rfl fun x => by simp [sum_apply', ha.src, ha.tgt]

open scoped Classical in
theorem sum_map_le (X Y : C.Ob) (h : ∀ i ∈ s, (f i).map U ≤ V) :
    (X.sum Y s f).map U ≤ V := by
  refine map_le_iff.mpr fun x hx => ?_
  rw [sum_apply']
  exact V.sum_mem fun i hi =>
    Y.id_mem_of_mem (h i hi ((f i).mem_map_of_mem (X.id_mem_of_mem hx)))

open scoped Classical in
theorem sum_map_le_sup (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (U : C.Cut) :
    (X.sum Y s f).map U ≤ s.sup fun i => (f i).map U :=
  sum_map_le X Y fun _ hi => Finset.le_sup (f := fun i => (f i).map U) hi

open scoped Classical in
theorem sum_comm (X Y : C.Ob) (s : Finset ι) (t : Finset κ) (a : ι → κ → C.Arr) :
    X.sum Y s (fun i => X.sum Y t fun j => a i j) =
      X.sum Y t (fun j => X.sum Y s fun i => a i j) :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply (s := s), sum_apply (s := t) (f := fun j => X.sum Y s fun i => a i j)]
      <;> try exact fun _ _ => ⟨rfl,rfl⟩
    simp only [sum_apply']
    exact Finset.sum_comm

variable [Finite ι]

open scoped Classical in
theorem sumAll_congr (X Y : C.Ob) (h : ∀ i, f i = g i) :
    X.sumAll Y f = X.sumAll Y g := by rw [funext h]

open scoped Classical in
theorem sumAll_zero (h : ∀ i, f i = X.zero Y) :
    X.sumAll Y f = X.zero Y := sum_zero fun i _ => h i

open scoped Classical in
theorem sumAll_eq_single (i : ι) (hf : f i :ₒ X ⟶ Y)
    (hz : ∀ j, j ≠ i → f j = X.zero Y) :
    X.sumAll Y f = f i := by
  let := Fintype.ofFinite ι
  exact sum_eq_single (Finset.mem_univ i) hf fun j _ => hz j

open scoped Classical in
theorem sumAll_neg (X Y : C.Ob) (f : ι → C.Arr) :
    X.sumAll Y (fun i => -f i) = -X.sumAll Y f := sum_neg ..

open scoped Classical in
theorem sumAll_add (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i + g i) = X.sumAll Y f + X.sumAll Y g :=
  sum_add X Y fun i _ => hp i

open scoped Classical in
theorem sumAll_sub (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i - g i) = X.sumAll Y f - X.sumAll Y g :=
  sum_sub X Y fun i _ => hp i

open scoped Classical in
theorem comp_sumAll (X : C.Ob) {a : C.Arr} (ha : a :ₒ Y ⟶ Z)
    (f : ι → C.Arr) :
    a ⊚ X.sumAll Y f = X.sumAll Z fun i => a ⊚ f i :=
  comp_sum X ha _ f

open scoped Classical in
theorem sumAll_comp (Z : C.Ob) {a : C.Arr} (ha : a :ₒ X ⟶ Y)
    (f : ι → C.Arr) :
    Y.sumAll Z f ⊚ a = X.sumAll Z fun i => f i ⊚ a :=
  sum_comp Z ha _ f

open scoped Classical in
theorem sumAll_map_le (X Y : C.Ob) (h : ∀ i, (f i).map U ≤ V) :
    (X.sumAll Y f).map U ≤ V :=
  sum_map_le X Y fun i _ => h i

variable [Finite κ]

open scoped Classical in
theorem sumAll_comm (X Y : C.Ob) (a : ι → κ → C.Arr) :
    X.sumAll Y (fun i => X.sumAll Y fun j => a i j) =
      X.sumAll Y (fun j => X.sumAll Y fun i => a i j) :=
  sum_comm X Y _ _ a

open scoped Classical in
theorem sumAll_reindex (X Y : C.Ob) (e : κ ≃ ι) (f : ι → C.Arr) :
    X.sumAll Y (fun i => f (e i)) = X.sumAll Y f :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [sumAll_apply', sumAll_apply']
    exact e.sum_comp (fun i => Y.id (f i (X.id x)))

end Ob

end OAI.NumberTheory.BSD.RADCOM.Sheet
