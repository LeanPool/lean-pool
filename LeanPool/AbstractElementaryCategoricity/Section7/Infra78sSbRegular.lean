/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: regularity of θ⁺
- excerpt: aec.tex 2994 "Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside
  some U_α."
- note: piece of `infra_78s_sb_chain`: at most θ stages below θ⁺ are bounded by a stage. Proved
  (Dec 8): θ⁺ is regular (`Cardinal.isRegular_succ`), so the supremum of at most θ stages plus one
  is still a stage. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- **Regularity of θ⁺.** -/
theorem infra_78s_sb_regular {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {J : Type u}
    (f : J → (Order.succ θ).ord.ToType) (hJ : #J ≤ θ) : ∃ α, ∀ a, f a < α := by
  have hc : #J < (Order.succ θ).ord.cof := by
    rw [(Cardinal.isRegular_succ hθ).cof_ord]
    exact hJ.trans_lt (Order.lt_succ_of_not_isMax (not_isMax θ))
  have hs := Ordinal.iSup_add_one_lt_of_lt_cof hc (fun a => (Ordinal.ToType.toOrd (f a)).property)
  refine ⟨Ordinal.ToType.mk ⟨_, hs⟩, fun a => ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  change (Ordinal.ToType.toOrd (f a)).val < ⨆ i, (Ordinal.ToType.toOrd (f i)).val + 1
  exact (Order.lt_add_one_iff.2 le_rfl).trans_le
    (le_ciSup (f := fun i => (Ordinal.ToType.toOrd (f i)).val + 1) (Ordinal.bddAbove_of_small (s :=
      Set.range _)) a)

end
end AEC
