/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P99.Def

/-! # Database of Ring Theory logic entry 000155 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000155`: "ring is simple socle on the right ===> ring is finitely generated socle on
the right".

Both properties are stated for the *left* socle per this repo's convention; `P98` and `P99`
both refer to the shared `socle` from `DartLean/Slop/Socle/Socle.lean`.

A simple module is cyclic, hence finitely generated: if the socle `s` is simple then it is an
atom of the ideal lattice, so picking any `x ∈ s` with `x ≠ 0` the principal left ideal
`span R {x}` is a nonzero subideal of `s` and therefore equals `s`. -/
@[dart_ring_theorem]
theorem T155 : P98.left R → P99.left R := by
  dsimp [P98, P99]
  intro h
  set s : Ideal R := Ring.socle R with hs
  have hatom : IsAtom s := isSimpleModule_iff_isAtom.mp h
  -- `s ≠ ⊥`, so it contains a nonzero element `x`.
  obtain ⟨x, hxs, hx0⟩ : ∃ x ∈ s, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hatom.1 (eq_bot_iff.mpr fun y hy ↦ Submodule.mem_bot R |>.mpr (hcon y hy))
  have hle : Submodule.span R {x} ≤ s := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hxs
  have hne : Submodule.span R {x} ≠ ⊥ := by
    intro hc
    exact hx0 (Submodule.mem_bot R |>.mp (hc ▸ Submodule.mem_span_singleton_self x))
  have : Submodule.span R {x} = s := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hatom.2 _ hlt) hne
    · exact heq
  exact ⟨{x}, by simpa using this⟩

end DartLean
