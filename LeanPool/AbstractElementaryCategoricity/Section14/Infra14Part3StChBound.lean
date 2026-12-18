/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and
  the next requested enumeration segments.
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes,
  and the next requested enumeration segments.

Finitely many cardinals below the infinite κ, and γ < κ, have a common bound χ with γ ≤ χ < κ
(aec.tex 5262, 5264). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

theorem infra_14_3_st_ch_bound {κ γ : Cardinal.{u}} (_hκ : ℵ₀ ≤ κ) (hγκ : γ < κ)
    {ι : Type u} [Finite ι] (a : ι → Cardinal.{u}) (ha : ∀ i, a i < κ) :
    ∃ χ, γ ≤ χ ∧ χ < κ ∧ ∀ i, a i ≤ χ := by
  classical
  let := Fintype.ofFinite ι
  have hbot : (⊥ : Cardinal.{u}) < κ := lt_of_le_of_lt bot_le hγκ
  refine ⟨γ ⊔ Finset.univ.sup a, le_sup_left, sup_lt_iff.2 ⟨hγκ, ?_⟩, fun i => ?_⟩
  · exact (Finset.sup_lt_iff hbot).2 fun i _ => ha i
  · exact (Finset.le_sup (f := a) (Finset.mem_univ i)).trans le_sup_right

end
end AEC
