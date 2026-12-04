/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def

import Mathlib.LinearAlgebra.Isomorphisms

/-! # Database of Ring Theory logic entry 000121 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000121`: *"ring is dual on the right `===>` ring is Kasch on the right."*

Both `PROP_000091` (dual) and `PROP_000081` (Kasch) carry side code `3` ("on the right") and are
recorded `symmetric: false`, so the whole rule is mirrored at once and every occurrence is `.left`
(settled repo convention): **a left dual ring is left Kasch.**

* `P91.left R` unfolds to `l.ann (r.ann B) = B` for every left ideal `B`, where
  `r.ann B = {y | ∀ b ∈ B, b * y = 0}` and `l.ann A = {x | ∀ y ∈ A, x * y = 0}`.
* `P81.left R` unfolds to: every simple left `R`-module is isomorphic to a minimal left ideal
  (`I : Submodule R R` with `IsSimpleModule R I`).

**Proof.** Let `M` be a simple left `R`-module and pick `0 ≠ x : M`. The map
`f : R →ₗ[R] M`, `r ↦ r • x`, is surjective (its range is `R ∙ x = ⊤` by simplicity), so
`R ⧸ ker f ≃ₗ M` and `m := ker f` is a coatom of `Submodule R R`, i.e. a maximal left ideal.

Left duality applied to `m` gives `l.ann (r.ann m) = m`. If `r.ann m` were `0`, then
`l.ann (r.ann m) = l.ann {0} = R`, forcing `m = ⊤` — impossible. So pick `0 ≠ a` with
`b * a = 0` for all `b ∈ m`.

Now let `g : R →ₗ[R] R`, `r ↦ r * a`. Then `m ≤ ker g` (that is what `a ∈ r.ann m` says) and
`ker g ≠ ⊤` (since `1 * a = a ≠ 0`), so maximality of `m` gives `ker g = m`. Hence

`M ≃ₗ R ⧸ m = R ⧸ ker g ≃ₗ range g = Ra`,

so `Ra` is a minimal left ideal isomorphic to `M`.

(This is the "dual `⟹` Kasch" step of `T85` (`LOG_000085`), which uses it to reduce that rule to
`T84`'s equivalence "left PF `↔` left self-injective + left Kasch".) -/
@[dart_ring_theorem]
theorem T121 : P91.left R → P81.left R := by
  dsimp only [P91, P81, RingProperty.left]
  intro hdual M _ _ hM
  -- A nonzero element of the simple module `M`.
  have : Nontrivial M := hM.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  set f : R →ₗ[R] M := LinearMap.toSpanSingleton R M x with hf
  have hspan : Submodule.span R {x} = ⊤ := by
    rcases hM.eq_bot_or_eq_top (Submodule.span R {x}) with h1 | h1
    · exact absurd (Submodule.span_eq_bot.mp h1 x rfl) hx
    · exact h1
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Submodule.span R {x} := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩
  set m : Submodule R R := LinearMap.ker f with hm
  -- `m` is a maximal left ideal, because `R ⧸ m ≃ₗ M` is simple.
  have hcoatom : IsCoatom m :=
    isSimpleModule_iff_isCoatom.mp
      ((f.quotKerEquivOfSurjective hsurj).isSimpleModule_iff.mpr hM)
  -- Left duality forces the right annihilator of `m` to be nonzero.
  have hrann : ∃ a : R, a ≠ 0 ∧ ∀ b ∈ m, b * a = 0 := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ y : R, (∀ b ∈ m, b * y = 0) → y = 0 := by
      intro y hy
      by_contra hy0
      obtain ⟨b, hb, hby⟩ := hcon y hy0
      exact hby (hy b hb)
    refine hcoatom.1 ?_
    have hset := hdual m
    refine Submodule.eq_top_iff'.mpr fun z => ?_
    rw [← SetLike.mem_coe, ← hset]
    intro y hy
    rw [hzero y hy, mul_zero]
  obtain ⟨a, ha0, ha⟩ := hrann
  -- `g : r ↦ r * a` has kernel exactly `m`.
  set g : R →ₗ[R] R := LinearMap.toSpanSingleton R R a with hg
  have hle : m ≤ LinearMap.ker g := by
    intro b hb
    simpa [hg, LinearMap.mem_ker, LinearMap.toSpanSingleton, smul_eq_mul] using ha b hb
  have hkerne : LinearMap.ker g ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ LinearMap.ker g := htop ▸ Submodule.mem_top
    simp only [hg, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact ha0 h1
  have hkereq : LinearMap.ker g = m := by
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd (hcoatom.2 _ hlt) hkerne
    · exact heq.symm
  -- `M ≃ₗ R ⧸ m = R ⧸ ker g ≃ₗ range g = Ra`, a minimal left ideal.
  let e : M ≃ₗ[R] LinearMap.range g :=
    ((f.quotKerEquivOfSurjective hsurj).symm.trans
      (Submodule.quotEquivOfEq m (LinearMap.ker g) hkereq.symm)).trans g.quotKerEquivRange
  exact ⟨LinearMap.range g, e.isSimpleModule_iff.mp hM, ⟨e⟩⟩

end DartLean
