/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P103.Def
public import Mathlib.Algebra.Module.Injective

/-! # Cofaithful modules

`IsCofaithful`; finitely cogenerated ⟹ cofaithful; left self-injective ⟹ generators.
-/

@[expose] public section

universe u v

namespace DartLean

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The annihilator of a single element, as a left ideal: `ann x = {r | r • x = 0}`. -/
abbrev elemAnn (R : Type u) [Ring R] {M : Type v} [AddCommGroup M] [Module R M] (x : M) :
    Ideal R :=
  LinearMap.ker (LinearMap.toSpanSingleton R M x)

theorem mem_elemAnn_iff {x : M} {r : R} : r ∈ elemAnn R x ↔ r • x = 0 := Iff.rfl

/-- A module `M` is **cofaithful** (Faith's terminology; also "`M` cogenerates `R`") when `R`
embeds into a *finite* power of `M`.

Cofaithful always implies faithful. The converse fails over a general ring: over the Weyl algebra
`A₁(k)` (`k` of characteristic zero) the simple module `k[x]` is cyclic and faithful — `A₁(k)` is
simple — yet not cofaithful, since `⋂ₖ ann xₖ = 0` for finitely many `xₖ` would exhibit `A₁(k)` as
a submodule of a semisimple module of finite length, forcing it to be left Artinian. What goes
wrong in general is that `ann M` is only the largest *two-sided* ideal inside `⋂ᵢ ann mᵢ`, not the
intersection itself. `isCofaithful_of_faithful` below shows the converse *does* hold whenever `R`
is finitely cogenerated as a left module over itself. -/
def IsCofaithful (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∃ (n : ℕ) (j : R →ₗ[R] (Fin n → M)), Function.Injective j

/-- Over a **finitely cogenerated** ring every faithful left module is cofaithful.

`M` is faithful exactly when `⨅ x : M, ann x = ⊥`, an intersection of *left ideals*. Finite
cogeneration of `_RR` (`P103`) hands back a finite subfamily `x₀ … xₙ₋₁` with
`⨅ k, ann xₖ = ⊥`, which is precisely injectivity of `r ↦ (r • xₖ)ₖ : R → Mⁿ`.

`M` is **not** assumed finitely generated: finite cogeneration does the work that, over a
commutative ring, is done by "`ann M = ⋂ᵢ ann mᵢ` for a finite generating set" (an identity that
fails over a noncommutative ring, where `ann M` is only the largest two-sided ideal inside
`⋂ᵢ ann mᵢ`).

`P103` only allows index types in `R`'s own universe, so the family is reindexed by the set of
left ideals of the form `ann x` — a subtype of `Ideal R`, hence in `Type u` — which is harmless
since only the image of the family in `Ideal R` matters. -/
theorem isCofaithful_of_faithful (hfc : P103.left R) [FaithfulSMul R M] : IsCofaithful R M := by
  classical
  -- Reindex the annihilators `ann x` by the left ideals they cut out, to land in `Type u`.
  let ι : Type u := {I : Ideal R // ∃ x : M, elemAnn R x = I}
  have hbot : (⨅ I : ι, (I : Ideal R)) = ⊥ := by
    refine le_antisymm (fun r hr => ?_) bot_le
    rw [Submodule.mem_iInf] at hr
    refine Submodule.mem_bot _ |>.mpr
      (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x => ?_)
    have := hr ⟨elemAnn R x, x, rfl⟩
    rw [mem_elemAnn_iff] at this
    rw [this, zero_smul]
  obtain ⟨s, hs⟩ := hfc ι (fun I => (I : Ideal R)) hbot
  -- Pick, for each ideal in the finite subfamily, an element of `M` cutting it out.
  choose w hw using fun I : ι => I.property
  refine ⟨s.card, LinearMap.pi fun k => LinearMap.toSpanSingleton R M (w (s.equivFin.symm k)), ?_⟩
  rw [← LinearMap.ker_eq_bot]
  refine le_antisymm (fun r hr => ?_) bot_le
  simp only [LinearMap.mem_ker, LinearMap.pi_apply, funext_iff, Pi.zero_apply,
    LinearMap.toSpanSingleton_apply] at hr
  rw [← hs]
  simp only [Submodule.mem_iInf]
  intro I hI
  have hk := hr (s.equivFin ⟨I, hI⟩)
  rw [Equiv.symm_apply_apply] at hk
  have : r ∈ elemAnn R (w I) := hk
  rwa [hw I] at this

/-- Over a **left self-injective** ring every cofaithful left module is a generator.

An injection `j : R ↪ Mⁿ` together with `id : R →ₗ[R] R` extends, by injectivity of `_RR`, to a
retraction `g : Mⁿ →ₗ[R] R` with `g ∘ j = id`; such a `g` is surjective, which is exactly the
generator witness `P79` asks for.

`Module.Injective.extension_property` is used rather than `Module.Injective.out`, because the
latter only quantifies over test modules in `R`'s own universe while `M` here is arbitrary; the
`Small.{u} R` side condition it needs is `small_self`. -/
theorem exists_surjective_of_isCofaithful (hinj : Module.Injective R R)
    (h : IsCofaithful R M) : ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f := by
  obtain ⟨n, j, hj⟩ := h
  have := hinj
  obtain ⟨g, hg⟩ := Module.Injective.extension_property R R _ _ j hj LinearMap.id
  exact ⟨n, g, fun r => ⟨j r, by simpa using DFunLike.congr_fun hg r⟩⟩

/-- **A left self-injective, finitely cogenerated ring is left FPF** — indeed every faithful left
module, finitely generated or not, is a generator. This is the content of `T82`. -/
theorem exists_surjective_of_faithful (hinj : Module.Injective R R) (hfc : P103.left R)
    [FaithfulSMul R M] : ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f :=
  exists_surjective_of_isCofaithful hinj (isCofaithful_of_faithful hfc)

end DartLean
