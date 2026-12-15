/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P16.Def

/-! # Database of Ring Theory logic entry 000143 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000143`: "ring is fully semiprime ===> ring is semiprime".

`P16` says every *proper* two-sided ideal `I` has semiprime quotient `R ⧸ I`. Taking `I = ⊥`
(proper as soon as `R` is nontrivial) and using `semiprime_quotient_iff`, the hypothesis says
exactly `a R a ⊆ ⊥ → a ∈ ⊥`, i.e. `R` itself is semiprime.

The degenerate case `R = 0` is handled separately: there `⊥ = ⊤`, so `P16` gives nothing, but
`P11` holds vacuously since every element is `0`. -/
@[dart_ring_theorem]
theorem T143 : P16 R → P11 R := by
  dsimp [P16, P11]
  intro h a ha
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hbot : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
      intro hc
      have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hc ▸ TwoSidedIdeal.mem_top _
      -- membership in `⊥` is definitionally equality with `0`
      exact one_ne_zero (show (1 : R) = 0 from h1)
    -- `a * r * a ∈ ⊥` is definitionally `a * r * a = 0`
    exact (semiprime_quotient_iff (⊥ : TwoSidedIdeal R)).mp (h ⊥ hbot) a fun r ↦ ha r

end DartLean
