/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Wt
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Ten
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Weave.Defs

/-!
# Tensor permutation arrows (definitions)

`open Ob`. For words of objects indexed by labels:

* `l.ten X`, `s.ten X` (list, Finset) is the tensor in the given order
  (`toList` order for Finset).
* `weave X l l'`: canonical permutation from one list word to the other,
  when lists are permutations and have no duplicate labels.
* `Weave.of X` is the canonical Weave with slots `X`, object `s.ten X`.
* `reTen`, `splitTen`, `groupTen`, `groupTen'` express reindexing and
  grouping for tensor products over all labels in a `Fintype`.

Each arrow is well typed even with hypotheses missing for its laws.
-/

@[expose] public section
noncomputable section

namespace List
variable {ι κ A : Type*} [Monoid A]

/-- The tensor product of the objects `X i` in the order of the list `l`. -/
def ten (l : List ι) (X : ι → A) : A := (l.map X).prod

@[simp] theorem ten_nil (X : ι → A) : ([] : List ι).ten X = 1 := rfl

@[simp] theorem ten_cons (i : ι) (l : List ι) (X : ι → A) :
    (i :: l).ten X = X i * l.ten X := by rw [ten, map_cons, prod_cons, ten]

@[simp] theorem ten_append (l m : List ι) (X : ι → A) :
    (l ++ m).ten X = l.ten X * m.ten X := by
  rw [ten, map_append, prod_append, ten, ten]

@[simp] theorem ten_map (l : List κ) (f : κ → ι) (X : ι → A) :
    (l.map f).ten X = l.ten (fun k => X (f k)) := by rw [ten, map_map]; rfl

@[simp] theorem ten_flatMap (l : List κ) (f : κ → List ι) (X : ι → A) :
    (l.flatMap f).ten X = l.ten (fun k => (f k).ten X) :=
  prod_map_flatMap ..

theorem ten_congr {l : List ι} {X Y : ι → A} (h : ∀ i ∈ l, X i = Y i) :
    l.ten X = l.ten Y := by rw [ten, ten, map_congr_left h]

@[simp] theorem ten_one (l : List ι) : l.ten (fun _ => (1 : A)) = 1 := by
  induction l <;> simp [*]

@[simp] theorem _root_.Finset.ten_toList (s : Finset ι) (X : ι → A) :
    s.toList.ten X = s.ten X := rfl

end List

theorem Finset.ten_univ_unique {ι A : Type*} [Monoid A] [Fintype ι]
    [Subsingleton ι] (X : ι → A) (i : ι) : Finset.univ.ten X = X i := by
  have h : Finset.univ = ({i} : Finset ι) := by
    ext j; simp [show j = i from Subsingleton.elim ..]
  rw [h, Finset.ten_singleton]

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

attribute [wt] List.ten_nil List.ten_cons List.ten_append List.ten_map List.ten_flatMap
  List.ten_one Finset.ten_toList Finset.ten_singleton Finset.ten_empty Finset.ten_one

variable {C : Sheet} [C.Tensor] {ι κ ν : Type*}

namespace Arr

@[simp, wt] theorem src_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).src = l.ten (fun i => (f i).src) := by
  induction l <;> simp [*]

@[simp, wt] theorem tgt_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).tgt = l.ten (fun i => (f i).tgt) := by
  induction l <;> simp [*]

@[simp, wt] theorem src_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).src = s.ten (fun i => (f i).src) :=
  src_list_ten s.toList f

@[simp, wt] theorem tgt_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).tgt = s.ten (fun i => (f i).tgt) :=
  tgt_list_ten s.toList f

variable {X Y : ι → C.Ob} {f : ι → C.Arr}

theorem list_ten_on {l : List ι} (h : ∀ i ∈ l, f i :ₒ X i ⟶ Y i) :
    l.ten f :ₒ l.ten X ⟶ l.ten Y :=
  ⟨(src_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).src),
   (tgt_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).tgt)⟩

theorem ten_on {s : Finset ι} (h : ∀ i ∈ s, f i :ₒ X i ⟶ Y i) :
    s.ten f :ₒ s.ten X ⟶ s.ten Y :=
  list_ten_on (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

end Arr

/-- Permutation arrows by block swaps. -/
inductive Route (X : ι → C.Ob) : List ι → List ι → C.Arr → Prop
  | id (l) : Route X l l (l.ten X).id
  | swap (l k) : Route X (l ++ k) (k ++ l) ((l.ten X).swap (k.ten X))
  | mul {l k l' k' a b} :
      Route X l l' a → Route X k k' b → Route X (l ++ k) (l' ++ k') (a*b)
  | comp {l k m a b} : Route X k m b → Route X l k a → Route X l m (b ⊚ a)

/-- Canonical permutation for lists (of distinct labels). -/
def weave (X : ι → C.Ob) (l k : List ι) : C.Arr :=
  pick (l.ten X) (k.ten X) (Route X l k)

theorem weave_on (X : ι → C.Ob) (l k : List ι) :
    weave X l k :ₒ l.ten X ⟶ k.ten X :=
  pick_on ..

@[simp, wt] theorem src_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).src = l.ten X :=
  (weave_on ..).src

@[simp, wt] theorem tgt_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).tgt = k.ten X :=
  (weave_on ..).tgt

open scoped Classical in
/-- The canonical Weave on slots X. -/
def Weave.of (X : ι → C.Ob) : C.Weave ι where
  obj s := s.ten X
  unit := 1
  mul s t := weave X (s.toList ++ t.toList) (s ∪ t).toList

open scoped Classical in
@[simp, wt] theorem Weave.of_obj (X : ι → C.Ob) (s : Finset ι) :
    (of X).obj s = s.ten X := rfl

open scoped Classical in
@[simp, wt] theorem Weave.of_unit (X : ι → C.Ob) :
    (of X).unit = 1 := rfl

open scoped Classical in
theorem Weave.of_mul (X : ι → C.Ob) [DecidableEq ι] (s t : Finset ι) :
    (of X).mul s t = weave X (s.toList ++ t.toList) (s ∪ t).toList := by
  unfold of
  dsimp
  congr
  exact Subsingleton.elim _ _

namespace Ob
open Finset

variable [Fintype ι] [Fintype κ]
variable (X : ι → C.Ob)

open scoped Classical in
/-- The permutation arrow reindexing a finite tensor product along the equivalence `e : κ ≃ ι`. -/
def reTen (e : κ ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.map e)

open scoped Classical in
/-- The permutation arrow regrouping a finite tensor over `ι` into the factors from `κ` followed by
those from `ν`. -/
def splitTen [Fintype ν] (e : κ ⊕ ν ≃ ι) : C.Arr :=
  weave X univ.toList
    (univ.toList.map (fun i => e (.inl i)) ++ univ.toList.map (fun j => e (.inr j)))

open scoped Classical in
/-- The permutation arrow regrouping a finite tensor over `ι ≃ κ × ν` into blocks indexed by `κ`. -/
def groupTen [Fintype ν] (e : κ × ν ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j))

variable {τ : κ → Type*} [∀ i, Fintype (τ i)]

open scoped Classical in
/-- The permutation arrow regrouping a finite tensor indexed by a sigma type into blocks indexed by
the first component. -/
def groupTen' (e : (Σ i : κ, τ i) ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩)

variable [Fintype ν]

open scoped Classical in
@[simp, wt] theorem src_reTen (e : κ ≃ ι) :
    (reTen X e).src = univ.ten X := by simp [reTen]

open scoped Classical in
@[simp, wt] theorem tgt_reTen (e : κ ≃ ι) :
    (reTen X e).tgt =
      univ.ten (fun i => X (e i)) := by
  simp [reTen]

open scoped Classical in
theorem reTen_on (e : κ ≃ ι) :
    reTen X e :ₒ univ.ten X ⟶
      univ.ten (fun i => X (e i)) := by wt

open scoped Classical in
@[simp, wt] theorem src_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).src = univ.ten X := by simp [splitTen]

open scoped Classical in
@[simp, wt] theorem tgt_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).tgt =
      univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))) := by
  simp [splitTen]

open scoped Classical in
theorem splitTen_on (e : κ ⊕ ν ≃ ι) :
    splitTen X e :ₒ univ.ten X ⟶
      univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))) := by wt

open scoped Classical in
@[simp, wt] theorem src_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).src = univ.ten X := by simp [groupTen]

open scoped Classical in
@[simp, wt] theorem tgt_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e (i,j)))) := by
  simp [groupTen]

open scoped Classical in
theorem groupTen_on (e : κ × ν ≃ ι) :
    groupTen X e :ₒ univ.ten X ⟶
      univ.ten (fun i => univ.ten (fun j => X (e (i,j)))) := by wt

open scoped Classical in
@[simp, wt] theorem src_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).src = univ.ten X := by simp [groupTen']

open scoped Classical in
@[simp, wt] theorem tgt_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))) := by
  simp [groupTen']

open scoped Classical in
theorem groupTen'_on (e : (Σ i : κ, τ i) ≃ ι) :
    groupTen' X e :ₒ univ.ten X ⟶
      univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))) := by wt

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
