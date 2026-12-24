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
- step: the levels ρ and κ
- excerpt: aec.tex 2940-2942 "Choose a much larger eligible level κ and a cardinal ρ such that λ <
  ρ = ρ^λ, ρ^+ < κ. ... Such choices exist: first choose a sufficiently large power 2^ξ with ξ ≥ λ
  for ρ, and then choose an eligible κ above ρ^+ and all remaining bounds."
- note: piece of `infra_78s_engine`. Proved (Dec 8): ρ = 2^λ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The levels.** In any unbounded class `T'` there is `κ` with `λ < ρ = ρ^λ`, `ρ⁺ < κ`. -/
theorem infra_78s_en_levels (T' : Set Cardinal.{u})
    (hT' : ∀ c : Cardinal.{u}, ∃ κ, c ≤ κ ∧ κ ∈ T') (μ : Cardinal.{u}) (hμ0 : ℵ₀ ≤ μ) :
    ∃ ρ κ : Cardinal.{u}, κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧ Order.succ ρ < κ := by
  -- "first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ": ξ = λ, ρ = 2^λ.
  -- "then choose an eligible κ above ρ^+".
  obtain ⟨κ, hle, hκ⟩ := hT' (Order.succ (Order.succ ((2 : Cardinal.{u}) ^ μ)))
  refine ⟨2 ^ μ, κ, hκ, Cardinal.cantor μ, ?_, ?_⟩
  · rw [← Cardinal.power_mul, Cardinal.mul_eq_self hμ0]
  · exact (Order.lt_succ_of_not_isMax (not_isMax _)).trans_le hle

end
end AEC
