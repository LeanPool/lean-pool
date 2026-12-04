/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P176.Def

/-! # Database of Ring Theory logic entry 000562 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000562`: "ring is Noetherian on the right ===> ring is semi-Noetherian on the
right".

Both `P64` (Noetherian) and `P176` (semi-Noetherian) are plain `RingProperty`s, so per this
repo's left-handed convention the statement is the *left*-handed one:
`IsNoetherianRing R` (Mathlib's `IsNoetherianRing` is ACC on `Ideal R = Submodule R R`, i.e.
*left* ideals) implies that every nonzero left ideal has a maximal proper submodule. DART's
right-handed sentence follows at the call site by instantiating this generic `R` at `Rᵐᵒᵖ`.

Proof: `set_has_maximal_iff_noetherian` turns the ACC into "every nonempty set of submodules has
a maximal member". Apply it to `{M : Ideal R | M < N}`, which is nonempty because `⊥ < N` (this
is exactly where `N ≠ ⊥` is used). The resulting `M` is `≤ N` and `≠ N`, and any `M'` with
`M ≤ M' ≤ N` is either `N` or (being `< N`, hence in the set) forced equal to `M` by maximality.

`P176` unfolds to an existential about the
submodule lattice. The argument only needs `N` to satisfy ACC, so the hypothesis is
stronger than necessary. -/
@[dart_ring_theorem]
theorem T562 : P64.left R → P176.left R := by
  dsimp [P64, P176]
  intro h N hN
  obtain ⟨M, hMlt, hMmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (isNoetherianRing_iff.mp h)
      {M : Ideal R | M < N} ⟨⊥, bot_lt_iff_ne_bot.mpr hN⟩
  refine ⟨M, le_of_lt hMlt, ne_of_lt hMlt, fun M' h1 h2 ↦ ?_⟩
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact Or.inr rfl
  · exact Or.inl (eq_of_le_of_not_lt h1 (hMmax M' hlt)).symm

end DartLean
