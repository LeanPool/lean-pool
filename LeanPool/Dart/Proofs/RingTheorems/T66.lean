/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P7.Def

/-! # Database of Ring Theory logic entry 000066 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000066`: "ring is domain ===> ring is Baer".

Both `P8` (domain) and `P7` (Baer) are `SymmetricRingProperty`s. In a domain every annihilator is
already trivial: for `X ⊆ R`, either `X ⊆ {0}`, in which case `leftAnnihilator X = ⊤`
    (complemented by
`⊥`), or `X` contains a nonzero element `x`, in which case `y * x = 0` forces `y = 0`, so
`leftAnnihilator X = ⊥` (complemented by `⊤`). Either way it is a direct summand of `R`. -/
@[dart_ring_theorem]
theorem T66 : P8 R → P7 R := by
  dsimp [P8, P7]
  intro h X
  by_cases hX : ∀ x ∈ X, x = (0 : R)
  · -- Everything annihilates `X`, so `lann X = ⊤`.
    refine ⟨⊥, ?_⟩
    have htop : leftAnnihilator X = ⊤ := by
      refine eq_top_iff.mpr fun y _ => ?_
      intro x hx
      rw [hX x hx, mul_zero]
    rw [htop]
    exact isCompl_top_bot
  · -- Some `x ∈ X` is nonzero, and `R` is a domain, so `lann X = ⊥`.
    push Not at hX
    obtain ⟨x, hxX, hx0⟩ := hX
    refine ⟨⊤, ?_⟩
    have hbot : leftAnnihilator X = ⊥ := by
      refine eq_bot_iff.mpr fun y hy => ?_
      have := hy x hxX
      rcases mul_eq_zero.mp this with h1 | h1
      · simpa using h1
      · exact absurd h1 hx0
    rw [hbot]
    exact isCompl_bot_top

end DartLean
