/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Plus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Wt

/-! Typing rules for stack calculus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

open scoped Classical in
attribute [wt] Ob.src_sum Ob.tgt_sum Ob.src_sumAll Ob.tgt_sumAll
open scoped Classical in
attribute [wt] stack_part

namespace Stack

open scoped Classical in
attribute [wt] src_inc tgt_inc src_pr tgt_pr src_lift tgt_lift src_desc tgt_desc
open scoped Classical in
attribute [wt] src_diag tgt_diag src_mat tgt_mat src_compare tgt_compare
open scoped Classical in
attribute [wt] pack_mem box_le_full mono_inc epi_pr iso_compare
open scoped Classical in
attribute [wt] reindex_total reindex_part zero_total unique_total unique_part single_total
  single_part pair_total pair_part plus_total plus_part

variable [Finite ι] [Finite κ] (s t : C.Stack ι) {f : ι → C.Arr}

open scoped Classical in
@[wt] theorem mono_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hm : ∀ i, (f i).Mono) : (s.diag t f).Mono :=
  (s.mono_diag_iff t hf).mpr hm

open scoped Classical in
@[wt] theorem epi_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hm : ∀ i, (f i).Epi) : (s.diag t f).Epi :=
  (s.epi_diag_iff t hf).mpr hm

open scoped Classical in
@[wt] theorem iso_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hm : ∀ i, (f i).Iso) : (s.diag t f).Iso :=
  (s.iso_diag_iff t hf).mpr hm

open scoped Classical in
@[wt] theorem stack_part_apply (X : ι → C.Ob) (i : ι) : (stack X).part i = X i := rfl

open scoped Classical in
@[wt] theorem reindex_part_apply (e : κ ≃ ι) (i : κ) :
    (s.reindex e).part i = s.part (e i) := rfl

open scoped Classical in
@[wt] theorem single_part_apply (X : C.Ob) (i : Unit) : (single X).part i = X := rfl

open scoped Classical in
@[wt] theorem pair_part_left (X Y : C.Ob) : (pair X Y).part false = X := rfl
open scoped Classical in
@[wt] theorem pair_part_right (X Y : C.Ob) : (pair X Y).part true = Y := rfl

open scoped Classical in
@[wt] theorem plus_part_left (v : C.Stack κ) (i : ι) :
    (s.plus v).part (.inl i) = s.part i := rfl

open scoped Classical in
@[wt] theorem plus_part_right (v : C.Stack κ) (j : κ) :
    (s.plus v).part (.inr j) = v.part j := rfl

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
