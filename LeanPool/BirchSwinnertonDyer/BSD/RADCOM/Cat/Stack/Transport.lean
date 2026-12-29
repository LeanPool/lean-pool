/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Wt

/-! Transporting stacks along isomorphisms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

open Ob Arr Cut
namespace Stack
variable [Finite ι] (s t : C.Stack ι)

/-! Move the total -/
section

variable (Y : C.Ob) (e : C.Arr) (he : e :ₒ s.total ⟶ Y) (hi : e.Iso)

open scoped Classical in
/-- Move a decomposition along an isomorphism. -/
@[implicit_reducible] def push (s : C.Stack ι) (Y : C.Ob) (e : C.Arr)
    (he : e :ₒ s.total ⟶ Y) (hi : e.Iso) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem s.part Y (fun i => e ⊚ s.inc i) (fun i => s.pr i ⊚ e.inv)
    (fun _ => by wt)
    (fun _ => by wt)
    (fun i j x => by simp [hi.inv_comp_apply, he.src, pr_inc_apply])
    (fun x => by
      simp only [comp_apply]
      rw [← map_sum, sum_inc_pr_apply, apply_id he.src, hi.comp_inv_apply, he.tgt])

open scoped Classical in
@[simp, wt] theorem push_total : (s.push Y e he hi).total = Y := rfl
open scoped Classical in
@[simp, wt] theorem push_part : (s.push Y e he hi).part = s.part := rfl
open scoped Classical in
@[wt] theorem push_part_apply (i : ι) : (s.push Y e he hi).part i = s.part i := rfl

open scoped Classical in
@[simp] theorem push_inc (i : ι) : (s.push Y e he hi).inc i = e ⊚ s.inc i := rfl
open scoped Classical in
@[simp] theorem push_pr (i : ι) : (s.push Y e he hi).pr i = s.pr i ⊚ e.inv := rfl

open scoped Classical in
theorem compare_push : s.compare (s.push Y e he hi) = e :=
  s.inc_ext (by wt) he fun i => s.compare_inc (s.push Y e he hi) rfl i

open scoped Classical in
theorem push_compare : (s.push Y e he hi).compare s = e.inv :=
  s.pr_ext (X := Y) (by wt) (by wt) fun i => (s.push Y e he hi).pr_compare s rfl i

open scoped Classical in
theorem push_pack (x : ι → C.El) : (s.push Y e he hi).pack x = e (s.pack x) := by
  simpa only [compare_push] using (s.compare_pack (s.push Y e he hi) rfl x).symm

open scoped Classical in
theorem push_box (U : ι → C.Cut) : (s.push Y e he hi).box U = e.map (s.box U) := by
  simpa only [compare_push] using (s.map_compare_box (s.push Y e he hi) rfl U).symm

open scoped Classical in
theorem push_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.push Y e he hi).lift X f = e ⊚ s.lift X f := by
  rw [lift, lift, comp_sumAll _ he]
  rfl

open scoped Classical in
theorem push_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.push Y e he hi).desc X f = s.desc X f ⊚ e.inv := by
  rw [desc, desc, sumAll_comp _ (show e.inv :ₒ Y ⟶ s.total by wt)]
  rfl

open scoped Classical in
theorem push_diag (t : C.Stack ι) (f : ι → C.Arr) :
    (s.push Y e he hi).diag t f = s.diag t f ⊚ e.inv := by
  rw [diag_eq_desc, push_desc]; rfl

open scoped Classical in
theorem diag_push (t : C.Stack ι) (f : ι → C.Arr) :
    t.diag (s.push Y e he hi) f = e ⊚ t.diag s f := by
  rw [diag_eq_lift, push_lift]; rfl

end

/-! Change parts -/
section

variable (p : ι → C.Ob) (e : ι → C.Arr)
  (he : ∀ i, e i :ₒ p i ⟶ s.part i) (hi : ∀ i, (e i).Iso)

open scoped Classical in
/-- Change parts of a stack. -/
@[implicit_reducible] def repart (s : C.Stack ι) (p : ι → C.Ob) (e : ι → C.Arr)
    (he : ∀ i, e i :ₒ p i ⟶ s.part i) (hi : ∀ i, (e i).Iso) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem p s.total (fun i => s.inc i ⊚ e i) (fun i => (e i).inv ⊚ s.pr i)
    (fun _ => by wt)
    (fun _ => by wt)
    (fun i j x => by
      rw [comp_apply, comp_apply, pr_inc_apply]
      split
      · subst j
        rw [id_apply_apply (he i).tgt, (hi i).inv_comp_apply, (he i).src]
      · rw [map_zero])
    (fun x => by
      rw [← s.sum_inc_pr_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [comp_apply, comp_apply, (hi i).comp_inv_apply, (he i).tgt,
          apply_id (s.src_inc i)])

open scoped Classical in
@[simp, wt] theorem repart_total : (s.repart p e he hi).total = s.total := rfl
open scoped Classical in
@[simp, wt] theorem repart_part : (s.repart p e he hi).part = p := rfl
open scoped Classical in
@[wt] theorem repart_part_apply (i : ι) : (s.repart p e he hi).part i = p i := rfl

open scoped Classical in
@[simp] theorem repart_inc (i : ι) : (s.repart p e he hi).inc i = s.inc i ⊚ e i := rfl
open scoped Classical in
@[simp] theorem repart_pr (i : ι) :
    (s.repart p e he hi).pr i = (e i).inv ⊚ s.pr i := rfl

open scoped Classical in
theorem repart_pack (x : ι → C.El) :
    (s.repart p e he hi).pack x = s.pack fun i => e i (x i) := rfl

open scoped Classical in
theorem repart_box (U : ι → C.Cut) :
    (s.repart p e he hi).box U = s.box fun i => (e i).map (U i) :=
  eq_of_forall_ge_iff fun W => by simp only [box_le_iff, repart_inc, map_comp]

open scoped Classical in
theorem repart_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.repart p e he hi).lift X f = s.lift X fun i => e i ⊚ f i := rfl

open scoped Classical in
theorem repart_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.repart p e he hi).desc X f = s.desc X fun i => f i ⊚ (e i).inv := rfl

open scoped Classical in
theorem repart_diag (t : C.Stack ι) (f : ι → C.Arr) :
    (s.repart p e he hi).diag t f = s.diag t fun i => f i ⊚ (e i).inv := rfl

open scoped Classical in
theorem diag_repart (t : C.Stack ι) (f : ι → C.Arr) :
    t.diag (s.repart p e he hi) f = t.diag s fun i => e i ⊚ f i := rfl

end

/-! Construct from inclusions or projections -/
section

variable (p : ι → C.Ob) (Y : C.Ob) (f : ι → C.Arr)

open scoped Classical in
/-- Construct a decomposition from the inclusions inducing an isomorphism.
The `inc` projection agrees with `f` when typed, but not definitionally. -/
@[implicit_reducible] def ofInc (hi : ((stack p).desc Y f).Iso) : C.Stack ι :=
  (stack p).push Y ((stack p).desc Y f) (by wt) hi

open scoped Classical in
/-- Construct a decomposition from projections. -/
@[implicit_reducible] def ofPr (hi : ((stack p).lift Y f).Iso) : C.Stack ι :=
  (stack p).push Y ((stack p).lift Y f).inv (by wt) hi.inv

section
variable (hi : ((stack p).desc Y f).Iso)

open scoped Classical in
@[simp, wt] theorem ofInc_total : (ofInc p Y f hi).total = Y := rfl
open scoped Classical in
@[simp, wt] theorem ofInc_part : (ofInc p Y f hi).part = p := rfl
open scoped Classical in
@[wt] theorem ofInc_part_apply (i : ι) : (ofInc p Y f hi).part i = p i := rfl

open scoped Classical in
theorem ofInc_inc (hf : ∀ i, f i :ₒ p i ⟶ Y) :
    (ofInc p Y f hi).inc = f :=
  funext fun i => (stack p).desc_inc hf i

end

section
variable (hi : ((stack p).lift Y f).Iso)

open scoped Classical in
@[simp, wt] theorem ofPr_total : (ofPr p Y f hi).total = Y := rfl
open scoped Classical in
@[simp, wt] theorem ofPr_part : (ofPr p Y f hi).part = p := rfl
open scoped Classical in
@[wt] theorem ofPr_part_apply (i : ι) : (ofPr p Y f hi).part i = p i := rfl

open scoped Classical in
theorem ofPr_pr (hf : ∀ i, f i :ₒ Y ⟶ p i) :
    (ofPr p Y f hi).pr = f := by
  funext i
  rw [ofPr, push_pr, hi.inv_inv]
  exact (stack p).pr_lift hf i

end

end

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
