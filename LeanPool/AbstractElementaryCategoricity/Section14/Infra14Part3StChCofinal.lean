/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Subchain

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: Let δ = cf(κ). Choose an increasing sequence (α_i : i < δ) of ordinals below κ, cofinal in
  κ.
- excerpt: Let δ = cf(κ). Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ,
  cofinal in κ

The stage indices (aec.tex 5256): a well-order J of type cf(κ), nonempty, without a largest
element, every proper initial segment of size below cf(κ), and an increasing cofinal map into the
ordinals below κ (as `κ.ord.ToType`). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

theorem infra_14_3_st_ch_cofinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Nonempty J)
      (α : J → κ.ord.ToType), Monotone α ∧ (∀ a, ∃ i, a < α i) ∧ (∀ i : J, ∃ j, i < j) ∧
      ∀ i : J, #(Set.Iio i) < κ.ord.cof := by
  have : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ))
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  obtain ⟨J, _, _, _, s, hs, hcof, -, hIio⟩ := MarkedChain85.regular_cofinal_subchain κ.ord.ToType
  rw [Ordinal.cof_toType] at hIio
  refine ⟨J, inferInstance, inferInstance, inferInstance, s, hs.monotone, ?_, ?_, hIio⟩
  · intro a
    obtain ⟨a', ha'⟩ := exists_gt a
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hcof a'
    exact ⟨i, ha'.trans_le hi⟩
  · intro i
    obtain ⟨a', ha'⟩ := exists_gt (s i)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hcof a'
    exact ⟨j, hs.lt_iff_lt.mp (ha'.trans_le hj)⟩

end
end AEC
