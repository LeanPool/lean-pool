/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:360-361
- step: J together with the supports of z* has cardinality µ.
- excerpt: aec.tex 4756 "Shrink J* to J together with supports for z*, so its cardinality is still
  µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_shrink {lab : Type u} {arity : lab → ℕ} {J Jstar : Type u} [LinearOrder J]
    [LinearOrder Jstar] (incl : J ↪o Jstar) {α : Type u} (zStar : α → SupportTerm lab arity Jstar)
    {μ : Cardinal.{u}} (hJ : #J = μ) (hμ : aleph0 ≤ μ) (hα : #α ≤ μ) :
    #↥(Set.range incl ∪ tupleSupport zStar) = μ := by
  classical
  apply le_antisymm
  · have h1 : #↥(Set.range incl) ≤ μ := hJ ▸ Cardinal.mk_range_le
    have hfin : ∀ a, #↥(termSupport (zStar a)) ≤ aleph0 := fun a => by
      unfold termSupport
      exact (Set.finite_range _).mk_lt_aleph0.le
    have h2 : #↥(tupleSupport zStar) ≤ μ := by
      unfold tupleSupport
      refine (Cardinal.mk_iUnion_le _).trans ?_
      have h3 : (⨆ a, #↥(termSupport (zStar a))) ≤ aleph0 := ciSup_le' hfin
      calc #α * ⨆ a, #↥(termSupport (zStar a)) ≤ μ * aleph0 := mul_le_mul' hα h3
        _ = μ := Cardinal.mul_eq_left hμ hμ Cardinal.aleph0_pos.ne'
    calc #↥(Set.range incl ∪ tupleSupport zStar) ≤ #↥(Set.range incl) + #↥(tupleSupport zStar) :=
          Cardinal.mk_union_le _ _
      _ ≤ μ + μ := add_le_add h1 h2
      _ = μ := Cardinal.add_eq_self hμ
  · calc μ = #↥(Set.range incl) := by rw [Cardinal.mk_range_eq _ incl.injective, hJ]
      _ ≤ _ := Cardinal.mk_le_mk_of_subset Set.subset_union_left

end
end AEC
