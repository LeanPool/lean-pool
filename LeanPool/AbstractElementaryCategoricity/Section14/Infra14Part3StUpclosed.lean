/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: The set Q is upward closed.
- excerpt: The set Q is upward closed: if s ∈ Q and s ⊆ t ∈ L, then $ κ ≤ κ_{t} ≤ $ κ, so t ∈ Q.

Q = {s ∈ L : κ_s = κ} is upward closed in L (aec.tex 5266).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_upclosed {n : ℕ} {L : Set (Finset (Fin n))} {γ κ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) :
    UpwardClosed L {s | s ∈ L ∧ A.kappa s = κ} := by
  rintro s t ⟨hs, hsκ⟩ hst ht
  exact ⟨ht, le_antisymm (hmax t ht) (hsκ ▸ A.mono s t hs ht hst)⟩

end
end AEC
