/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P89.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def

/-! # Database of Ring Theory logic entry 000118 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Core half of DART `LOG_000118`: ACC on left annihilators forces orthogonal finiteness.

`P89.left R` says every ascending `ℕ`-chain of left annihilators `{a | ∀ x ∈ X, a * x = 0}`
has an index `n` with `f (n + 1) ⊆ f n`.

Suppose `e : ℕ → R` are pairwise-orthogonal nonzero idempotents. Put
`f n := l.ann (e '' {k | n ≤ k})`, the left annihilator of the *tail* `{eₙ, eₙ₊₁, …}`. The tails
shrink, so `f` ascends, and every `f n` is a left annihilator by construction. ACC yields `n`
with `f (n + 1) ⊆ f n`. But `eₙ ∈ f (n + 1)`, because `eₙ * eₖ = 0` for every `k ≥ n + 1`
(orthogonality, `n ≠ k`); so `eₙ ∈ f n`, and taking `x := eₙ` there gives `eₙ * eₙ = 0`, i.e.
`eₙ = 0` by idempotence — contradicting `eₙ ≠ 0`. -/
private theorem T118_core (h : P89.left R) : P39 R := by
  rintro ⟨e, he, hne⟩
  set f : ℕ → Set R := fun n => {a : R | ∀ x ∈ e '' {k | n ≤ k}, a * x = 0} with hfdef
  have hann : ∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0} := fun n =>
    ⟨e '' {k | n ≤ k}, rfl⟩
  have hmono : ∀ n, f n ⊆ f (n + 1) := by
    intro n a ha x hx
    exact ha x (Set.image_mono (by intro k (hk : n + 1 ≤ k); exact Nat.le_of_succ_le hk) hx)
  obtain ⟨n, hn⟩ := h f hann hmono
  -- `eₙ` left-annihilates the tail starting at `n + 1`.
  have hmem : e n ∈ f (n + 1) := by
    rintro x ⟨k, hk, rfl⟩
    exact he.ortho (Nat.ne_of_lt hk)
  -- ... hence also the tail starting at `n`, which contains `eₙ` itself.
  have := hn hmem (e n) ⟨n, le_refl n, rfl⟩
  exact hne n (by rw [← he.idem n]; exact this)

/-- DART `LOG_000118`: *"ring is ACC annihilator on the left **or** right `===>` ring is
orthogonally finite."*

DART gives the hypothesis `PROP_000089` side code `4`, i.e. the *disjunction* of the two one-sided
readings, and the conclusion `PROP_000039` side code `0` (it is recorded `symmetric: true`). Since
`P89` is a plain `RingProperty`, the disjunction is spelled `P89.left R ∨ P89.right R`.

The right case reduces to the left one: `P89.right R` is by definition `P89.left Rᵐᵒᵖ`, so
`T118_core` at `Rᵐᵒᵖ` gives `P39 Rᵐᵒᵖ`, which transports back along
`SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T118 : (P89.left R ∨ P89.right R) → P39 R := by
  rintro (h | h)
  · exact T118_core h
  · exact (P39.symmetric_iff R).mpr (T118_core (R := Rᵐᵒᵖ) h)

end DartLean
