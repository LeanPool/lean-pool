/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Sum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Hom

/-! Typed and untyped sums of arrows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

namespace Ob.Hom
variable {X Y Z : C.Ob}

open scoped Classical in
@[simp] theorem arr_sum (s : Finset ι) (f : ι → X.Hom Y) :
    (∑ i ∈ s, f i).arr = X.sum Y s fun i => (f i).arr := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
    rw [Finset.sum_insert hn, arr_add, ih, Ob.sum_insert hn]
    exact (f i).on

open scoped Classical in
theorem arr_sumAll [Fintype ι] (f : ι → X.Hom Y) :
    (∑ i, f i).arr = X.sumAll Y fun i => (f i).arr := by rw [arr_sum, Ob.sumAll_eq]

open scoped Classical in
theorem comp_finset_sum (g : Y.Hom Z) (s : Finset ι) (f : ι → X.Hom Y) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.comp_sum X g.on]

open scoped Classical in
theorem finset_sum_comp (s : Finset ι) (g : ι → Y.Hom Z) (f : X.Hom Y) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.sum_comp Z f.on]

end Ob.Hom
end OAI.NumberTheory.BSD.RADCOM.Sheet
