/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Directed edge data for restriction volumes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

variable {ι κ M N α : Type}

/-! ### Index helpers -/

open scoped Classical in
/-- Put a value on one coordinate. -/
def atOne [Zero α] (i : ι) (x : α) : ι → α := fun j => if j = i then x else 0

open scoped Classical in
@[simp] lemma atOne_self [Zero α] (i : ι) (x : α) : atOne i x i = x := by simp [atOne]

open scoped Classical in
@[simp] lemma atOne_other [Zero α] {i j : ι} (h : j ≠ i) (x : α) :
    atOne i x j = 0 := by simp [atOne, h]

open scoped Classical in
@[simp] lemma atOne_zero [Zero α] (i : ι) : atOne i (0 : α) = 0 := by
  funext; simp [atOne]

open scoped Classical in
lemma atOne_add [AddMonoid α] (i : ι) (x y : α) :
    atOne i (x + y) = atOne i x + atOne i y := by
  funext j
  by_cases h : j = i <;> simp [h]

open scoped Classical in
/-- Append one coordinate. -/
def vaug (k : ι → α) (x : α) : ι ⊕ Unit → α := Sum.elim k (fun _ => x)

open scoped Classical in
@[simp] lemma vaug_inl (k : ι → α) (x : α) (i : ι) : vaug k x (.inl i) = k i := rfl

open scoped Classical in
@[simp] lemma vaug_inr (k : ι → α) (x : α) (u : Unit) : vaug k x (.inr u) = x := rfl

open scoped Classical in
@[simp] lemma vaug_zero [Zero α] : vaug (0 : ι → α) 0 = 0 := by funext i; cases i <;> rfl

open scoped Classical in
lemma vaug_add [Add α] (k l : ι → α) (x y : α) :
    vaug (k + l) (x + y) = vaug k x + vaug l y := by funext i; cases i <;> rfl

open scoped Classical in
/-- Forget one coordinate. -/
def verase (k : ι → α) (i : ι) : {j // j ≠ i} → α := k ∘ Subtype.val

open scoped Classical in
@[simp] lemma verase_apply (k : ι → α) (i : ι) (j : {j // j ≠ i}) :
    verase k i j = k j := rfl

open scoped Classical in
@[simp] lemma verase_zero [Zero α] (i : ι) : verase (0 : ι → α) i = 0 := rfl

open scoped Classical in
@[simp] lemma verase_add [Add α] (k l : ι → α) (i : ι) :
    verase (k + l) i = verase k i + verase l i := rfl

open scoped Classical in
@[simp] lemma verase_atOne [Zero α] (i : ι) (x : α) : verase (atOne i x) i = 0 := by
  funext j; exact atOne_other j.property x

open scoped Classical in
/-- Edge data with orientation reversal; `E i j` belongs to orientation `i → j`. -/
structure Edges (ι M : Type) [AddCommMonoid M] [StarAddMonoid M] where
  /-- The edge value in `M` for each oriented pair of indices. -/
  toFun : ι → ι → M
  diag : ∀ i, toFun i i = 0
  flip : ∀ i j, star (toFun i j) = toFun j i

namespace Edges

variable [AddCommMonoid M] [StarAddMonoid M] [AddCommMonoid N] [StarAddMonoid N]

open scoped Classical in
instance : CoeFun (Edges ι M) (fun _ => ι → ι → M) := ⟨toFun⟩

open scoped Classical in
attribute [simp] diag

open scoped Classical in
lemma coe_injective : Function.Injective (fun E : Edges ι M => E.toFun) := by
  rintro ⟨x, _, _⟩ ⟨y, _, _⟩ (h : x = y)
  cases h; rfl

open scoped Classical in
@[ext] lemma ext {E F : Edges ι M} (h : ∀ i j, E i j = F i j) : E = F :=
  coe_injective (funext fun i => funext (h i))

open scoped Classical in
@[simp] lemma mk_apply (f : ι → ι → M) (h h') (i j : ι) :
    mk f h h' i j = f i j := rfl

open scoped Classical in
instance : Zero (Edges ι M) := ⟨⟨0, by simp, by simp⟩⟩

open scoped Classical in
instance : Add (Edges ι M) where
  add E F := ⟨E.toFun + F.toFun, by simp, by simp [flip]⟩

open scoped Classical in
instance : SMul ℕ (Edges ι M) where
  smul n E := ⟨n • E.toFun, by simp, by simp [flip]⟩

open scoped Classical in
instance : AddCommMonoid (Edges ι M) :=
  Function.Injective.addCommMonoid toFun coe_injective rfl (by intros; rfl) (by intros; rfl)

open scoped Classical in
@[simp] lemma zero_apply (i j : ι) : (0 : Edges ι M) i j = 0 := rfl

open scoped Classical in
@[simp] lemma add_apply (E F : Edges ι M) (i j : ι) : (E + F) i j = E i j + F i j := rfl

open scoped Classical in
@[simp] lemma nsmul_apply (n : ℕ) (E : Edges ι M) (i j : ι) :
    (n • E) i j = n • E i j := rfl

open scoped Classical in
/-- Read one entry. -/
def eval (i j : ι) : Edges ι M →+ M where
  toFun E := E i j
  map_zero' := rfl
  map_add' _ _ := rfl

open scoped Classical in
@[simp] lemma eval_apply (E : Edges ι M) (i j : ι) : eval i j E = E i j := rfl

open scoped Classical in
@[simp] lemma sum_apply {τ : Type*} (s : Finset τ) (E : τ → Edges ι M) (i j : ι) :
    (∑ t ∈ s, E t) i j = ∑ t ∈ s, E t i j := map_sum (eval i j) E s

open scoped Classical in
/-- Change vertices. -/
def submatrix (E : Edges ι M) (f : κ → ι) : Edges κ M where
  toFun i j := E (f i) (f j)
  diag _ := E.diag _
  flip _ _ := E.flip _ _

open scoped Classical in
@[simp] lemma submatrix_apply (E : Edges ι M) (f : κ → ι) (i j : κ) :
    E.submatrix f i j = E (f i) (f j) := rfl

open scoped Classical in
@[simp] lemma submatrix_zero (f : κ → ι) : (0 : Edges ι M).submatrix f = 0 := rfl

open scoped Classical in
@[simp] lemma submatrix_add (E F : Edges ι M) (f : κ → ι) :
    (E + F).submatrix f = E.submatrix f + F.submatrix f := rfl

open scoped Classical in
@[simp] lemma submatrix_id (E : Edges ι M) : E.submatrix id = E := rfl

open scoped Classical in
lemma submatrix_submatrix (E : Edges ι M) (f : κ → ι) (g : α → κ) :
    (E.submatrix f).submatrix g = E.submatrix (f ∘ g) := rfl

open scoped Classical in
/-- Delete one vertex. -/
def erase (E : Edges ι M) (i : ι) : Edges {j // j ≠ i} M := E.submatrix Subtype.val

open scoped Classical in
@[simp] lemma erase_apply (E : Edges ι M) (i : ι) (j k : {j // j ≠ i}) :
    E.erase i j k = E j k := rfl

open scoped Classical in
@[simp] lemma erase_zero (i : ι) : (0 : Edges ι M).erase i = 0 := rfl

open scoped Classical in
@[simp] lemma erase_add (E F : Edges ι M) (i : ι) :
    (E + F).erase i = E.erase i + F.erase i := rfl

open scoped Classical in
/-- Change coefficients. -/
def map (E : Edges ι M) (f : M → N) (h0 : f 0 = 0)
    (hs : ∀ x, f (star x) = star (f x)) : Edges ι N where
  toFun i j := f (E i j)
  diag i := by rw [diag, h0]
  flip i j := by rw [← hs, flip]

open scoped Classical in
@[simp] lemma map_apply (E : Edges ι M) (f : M → N) (h0 hs) (i j : ι) :
    E.map f h0 hs i j = f (E i j) := rfl

open scoped Classical in
@[simp] lemma map_zero (f : M → N) (h0 hs) :
    (0 : Edges ι M).map f h0 hs = 0 := by ext; simp [h0]

open scoped Classical in
/-- Concatenate, specifying forward edges between old and new. -/
def block (E : Edges ι M) (F : Edges κ M) (g : ι → κ → M) : Edges (ι ⊕ κ) M where
  toFun := Sum.elim
    (fun i => Sum.elim (E i) (g i))
    (fun j => Sum.elim (fun i => star (g i j)) (F j))
  diag := by rintro (_|_) <;> simp
  flip := by rintro (_|_) (_|_) <;> simp [flip]

open scoped Classical in
@[simp] lemma block_zero :
    block 0 0 0 = (0 : Edges (ι ⊕ κ) M) := by
  apply ext; rintro (_|_) (_|_) <;> simp [block]

section

variable (E E' : Edges ι M) (F F' : Edges κ M) (g g' : ι → κ → M)

open scoped Classical in
@[simp] lemma block_inl_inl (i j : ι) :
    E.block F g (.inl i) (.inl j) = E i j := rfl

open scoped Classical in
@[simp] lemma block_inl_inr (i : ι) (j : κ) :
    E.block F g (.inl i) (.inr j) = g i j := rfl

open scoped Classical in
@[simp] lemma block_inr_inl (i : κ) (j : ι) :
    E.block F g (.inr i) (.inl j) = star (g j i) := rfl

open scoped Classical in
@[simp] lemma block_inr_inr (i j : κ) :
    E.block F g (.inr i) (.inr j) = F i j := rfl

open scoped Classical in
@[simp] lemma block_submatrix_inl : (E.block F g).submatrix Sum.inl = E := rfl

open scoped Classical in
@[simp] lemma block_submatrix_inr : (E.block F g).submatrix Sum.inr = F := rfl

open scoped Classical in
lemma block_add : block (E + E') (F + F') (g + g') = E.block F g + E'.block F' g' := by
  apply ext; rintro (_|_) (_|_) <;> simp

end

open scoped Classical in
/-- Append probe, specifying edges to it. -/
def aug (E : Edges ι M) (p : ι → M) : Edges (ι ⊕ Unit) M :=
  E.block 0 (fun i _ => p i)

open scoped Classical in
@[simp] lemma aug_zero : aug (0 : Edges ι M) 0 = 0 := block_zero

section

variable (E E' : Edges ι M) (p p' : ι → M)

open scoped Classical in
@[simp] lemma aug_inl_inl (i j : ι) :
    E.aug p (.inl i) (.inl j) = E i j := rfl

open scoped Classical in
@[simp] lemma aug_inl_inr (i : ι) (j : Unit) :
    E.aug p (.inl i) (.inr j) = p i := rfl

open scoped Classical in
@[simp] lemma aug_inr_inl (i : Unit) (j : ι) :
    E.aug p (.inr i) (.inl j) = star (p j) := rfl

open scoped Classical in
@[simp] lemma aug_inr_inr (i j : Unit) :
    E.aug p (.inr i) (.inr j) = 0 := rfl

open scoped Classical in
@[simp] lemma aug_submatrix_inl : (E.aug p).submatrix Sum.inl = E := rfl

open scoped Classical in
lemma aug_add : (E + E').aug (p + p') = E.aug p + E'.aug p' := by
  apply ext; rintro (_|_) (_|_) <;> simp

end

open scoped Classical in
/-- Pair of oriented edges; zero on repeated vertex. -/
def single (i j : ι) (x : M) : Edges ι M where
  toFun a b := if i = j then 0 else if a = i ∧ b = j then x
    else if a = j ∧ b = i then star x else 0
  diag a := by split_ifs <;> grind
  flip a b := by split_ifs <;> grind [star_zero, star_star]

open scoped Classical in
@[simp] lemma single_diag (i : ι) (x : M) : single i i x = 0 := by
  ext; simp [single]

open scoped Classical in
lemma single_apply (i j : ι) (x : M) (a b : ι) :
    single i j x a b = if i = j then 0 else if a = i ∧ b = j then x
      else if a = j ∧ b = i then star x else 0 := rfl

open scoped Classical in
@[simp] lemma single_self {i j : ι} (h : i ≠ j) (x : M) :
    single i j x i j = x := by simp [single_apply, h]

open scoped Classical in
@[simp] lemma single_self_symm {i j : ι} (h : i ≠ j) (x : M) :
    single i j x j i = star x := by rw [← flip, single_self h]

open scoped Classical in
lemma single_star (i j : ι) (x : M) : single i j (star x) = single j i x := by
  ext a b
  simp only [single_apply, star_star]
  split_ifs <;> grind

open scoped Classical in
@[simp] lemma single_zero (i j : ι) : single i j (0 : M) = 0 := by
  ext; simp [single_apply]

open scoped Classical in
lemma single_add (i j : ι) (x y : M) :
    single i j (x + y) = single i j x + single i j y := by
  ext
  simp only [single_apply, add_apply, star_add]
  split_ifs <;> simp

open scoped Classical in
@[simp] lemma erase_single_left (i j : ι) (x : M) : (single i j x).erase i = 0 := by
  ext a b; simp [single_apply, a.property, b.property]

open scoped Classical in
@[simp] lemma erase_single_right (i j : ι) (x : M) : (single i j x).erase j = 0 := by
  rw [← single_star, erase_single_left]

open scoped Classical in
/-- Expand over any transversal of oriented vertex pairs. -/
lemma sum_single (E : Edges ι M) (s : Finset (ι × ι))
    (h : ∀ i j : ι, i ≠ j → ((i,j) ∈ s ↔ (j,i) ∉ s)) :
    (∑ p ∈ s, single p.1 p.2 (E p.1 p.2)) = E := by
  let F := ∑ p ∈ s, single p.1 p.2 (E p.1 p.2)
  have step (i j : ι) (hne : i ≠ j) (hin : (i,j) ∈ s) : F i j = E i j := by
    unfold F
    rw [sum_apply, Finset.sum_eq_single_of_mem _ hin]
    · exact single_self hne _
    · have hout := (h i j hne).mp hin
      rintro ⟨a,b⟩ hin' hne'
      simp only [single_apply]; split_ifs <;> grind
  change F = E
  ext i j
  by_cases hne : i = j
  · simp [hne]
  by_cases hin : (i,j) ∈ s
  · exact step i j hne hin
  · rw [← flip, step j i (Ne.symm hne) ((h _ _ (Ne.symm hne)).mpr hin), flip]

open scoped Classical in
/-- Every coefficient. -/
def All (E : Edges ι M) (p : M → Prop) : Prop := ∀ i j, p (E i j)

open scoped Classical in
lemma All.submatrix {E : Edges ι M} {p : M → Prop} (h : E.All p) (f : κ → ι) :
    (E.submatrix f).All p := fun _ _ => h _ _

end Edges
end OAI.NumberTheory.BSD.RADCOM.C09
