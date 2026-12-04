/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P148.Def

/-! # Database of Ring Theory logic entry 000387 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000387`: *"ring is V ring on the right `===>` ring is max ring on the right."*

Both `P75` and `P148` are plain (non-symmetric) `RingProperty`s stated by DART on the right; per
this repo's left-handed convention both are formalized as their left versions, so the rule
becomes `P75.left R → P148.left R` (the right-handed form DART states is the instance at `Rᵐᵒᵖ`).

**Proof.** `P75` says the radical of every module vanishes: `sInf {N | IsCoatom N} = ⊥`. If some
nonzero module `M` had *no* maximal submodule, the set of coatoms of `Submodule R M` would be
empty and `sInf ∅ = ⊤`, so the V-ring condition would force `⊤ = ⊥` in `Submodule R M`, i.e.
`M = 0`, contradicting `Nontrivial M`. So every nonzero module has a maximal submodule, which is
`P148`. -/
@[dart_ring_theorem]
theorem T387 : P75.left R → P148.left R := by
  dsimp only [P75, P148, RingProperty.left]
  intro h M _ _ hnt
  by_contra hcon
  push Not at hcon
  have hempty : {N : Submodule R M | IsCoatom N} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun N hN => hcon N hN
  have hbot : (⊤ : Submodule R M) = ⊥ := by
    have := h M
    rwa [hempty, sInf_empty] at this
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hx : x = 0 := by
    have : x ∈ (⊥ : Submodule R M) := hbot ▸ (Submodule.mem_top (x := x))
    simpa using this
  have hy : y = 0 := by
    have : y ∈ (⊥ : Submodule R M) := hbot ▸ (Submodule.mem_top (x := y))
    simpa using this
  exact hxy (hx.trans hy.symm)

end DartLean
