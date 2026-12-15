/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def

/-! # Database of Ring Theory logic entry 000202 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000202`: *"ring is cogenerator ring on the right `===>` ring is Kasch on the
right."*

Both `PROP_000102` (cogenerator ring) and `PROP_000081` (Kasch) carry side code `3` ("on the
right") and are recorded `symmetric: false`.  Per this repo's left-handed convention both
are formalized on the **left** (`P102.left` = "`R` is a left cogenerator ring", `P81.left` =
"every simple left `R`-module embeds as a minimal left ideal"), so the theorem below is the
mirror image of DART's sentence; DART's literal right-handed reading is recovered by
instantiating `T202` at `Rᵐᵒᵖ`.  Crucially the *two* sides are relabelled *together*, so no
handedness mismatch is introduced.

Proof (Anderson–Fuller, *Rings and Categories of Modules*, §18): let `M` be a simple left
`R`-module.  Simplicity makes `M` nontrivial, so pick `m ≠ 0`; the cogenerator property supplies
`f : M →ₗ[R] R` with `f m ≠ 0`.  Then `ker f ≠ ⊤`, so by simplicity `ker f = ⊥` and `f` is
injective.  Hence `M ≃ₗ[R] range f`, and `range f : Submodule R R` is a left ideal that is a
simple module (being isomorphic to `M`), i.e. a minimal left ideal. -/
@[dart_ring_theorem]
theorem T202 : P102.{u}.left R → P81.left R := by
  intro h M _ _ hM
  have := hM
  have : Nontrivial M := hM.nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ := h M m hm
  -- `f ≠ 0` forces `ker f = ⊥` by simplicity of `M`.
  have hker : LinearMap.ker f = ⊥ := by
    rcases hM.eq_bot_or_eq_top (LinearMap.ker f) with h1 | h1
    · exact h1
    · have hmem : m ∈ LinearMap.ker f := h1 ▸ Submodule.mem_top
      exact absurd (LinearMap.mem_ker.mp hmem) hf
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  exact ⟨LinearMap.range f, IsSimpleModule.congr (LinearEquiv.ofInjective f hinj).symm,
    ⟨LinearEquiv.ofInjective f hinj⟩⟩

end DartLean
