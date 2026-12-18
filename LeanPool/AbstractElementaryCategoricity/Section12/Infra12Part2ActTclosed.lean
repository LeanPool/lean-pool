/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagram
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:425-427
- step: the levels closed under the stable-diagram threshold t (every bounded tuple's diagram is
  computed below µ) form an eligible class.
- excerpt: aec.tex 4768 "Refine the uniform levels for Lemma 12.3, the working packages, and the
  indicated one-dimensional layout bounds."; 2773 "We retain the eligible-subclass hypothesis of
  Convention 5.3; every larger auxiliary sufficiently closed level below is chosen in its unbounded
  refined subclass"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: added to the split of `infra_12_2_succ_active`
  because the alternating chain compares diagrams of bounded stages, which needs t(κ) < µ for every
  κ < µ ("sufficiently closed"); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_tclosed {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) :
    EligibleSubclass Set.univ {μ : Cardinal.{u} | ∀ κ < μ, SD.t κ < μ} := by
  refine ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩
  · let g : ℕ → Cardinal.{u} := fun k => Nat.rec κ (fun _ c => Order.succ (c ⊔ SD.t c)) k
    have hg : ∀ k, g (k + 1) = Order.succ (g k ⊔ SD.t (g k)) := fun k => rfl
    refine ⟨⨆ k, g k, le_ciSup (f := g) bddAbove_of_small 0, ?_⟩
    intro c hc
    obtain ⟨k, hk⟩ := (lt_ciSup_iff bddAbove_of_small).1 hc
    calc SD.t c ≤ SD.t (g k) := SD.mono _ _ hk.le
      _ < g (k + 1) := by rw [hg]; exact le_sup_right.trans_lt (Order.lt_succ _)
      _ ≤ ⨆ k, g k := le_ciSup (f := g) bddAbove_of_small (k + 1)
  · intro c hc
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
    exact (hf k c hk).trans_le (le_csSup bddAbove_of_small (Set.mem_range_self k))

end
end AEC
