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
- step: a bounded subsequence of the copies
- excerpt: aec.tex 2995 "For any fixed sufficient testing arity below λ, select a bounded
  subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_sh_build`. Pure cardinal arithmetic: below a limit cardinal `λ`, a
  subset of size `(τ + |L| + ℵ₀)⁺ < λ` of a family of at least `λ` copies. Proved (Dec 8). REPAIR
  OF STUB DECOMPOSITION: the stub assumed only ℵ₀ ≤ λ, under which it fails at λ = ℵ₀ (no
  uncountable subset has fewer than ℵ₀ coordinates); it now assumes ℵ₀ < λ, which holds at its only
  use (ℵ₀ ≤ θ < λ).
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- **A bounded subsequence.** -/
theorem infra_78s_sb_select {μ τ : Cardinal.{u}} {L κI : Type u}
    (hlim : ∀ x, x < μ → Order.succ x < μ) (hμ0 : ℵ₀ < μ) (hτ : τ < μ) (hL : #L < μ)
    (hI : μ ≤ #κI) :
    ∃ s : Set κI, τ + ℵ₀ < #s ∧ #(s × L) < μ := by
  have hc : max (τ + ℵ₀) #L < μ := max_lt (add_lt_of_lt hμ0.le hτ hμ0) hL
  obtain ⟨s, hs⟩ := le_mk_iff_exists_set.mp ((hlim _ hc).le.trans hI)
  refine ⟨s, ?_, ?_⟩
  · rw [hs]
    exact (le_max_left _ _).trans_lt (Order.lt_succ_of_not_isMax (not_isMax _))
  · rw [mk_prod, lift_id, lift_id, hs]
    exact mul_lt_of_lt hμ0.le (hlim _ hc) hL

end
end AEC
