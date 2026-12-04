/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.UniformDimension
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import TauCeti.Algebra.Module.Injective.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-! # Injective hulls (injective envelopes)

This file develops injective-hull theory (essential extensions, the injective-hull chapter) on top
of `DartLean/Slop/Injectivity/Essential.lean` (`IsEssential`, `IsEssentialIn`) and
`DartLean/Slop/ChainConditions/UniformDimension.lean` (`IsClosedSubmodule` and the Zorn-produced
    essential
closure).

## The one genuinely missing ingredient

Everything here rests on `exists_ker_eq_isEssentialIn_range`: if `M` is injective, `D ≤ M` and
`C` is **maximal** among the submodules disjoint from `D`, then the projection
`D ⊕ C → D ↪ M` extends to an endomorphism `f : M →ₗ[R] M` with

* `f|_D = id`, hence `D ≤ range f`;
* `ker f = C` exactly (`C ≤ ker f` is clear, and `ker f` is disjoint from `D`, so maximality of
  `C` forces equality);
* `D` **essential** in `range f`: for `0 ≠ f e ∈ range f`, `e ∉ ker f = C`, so `C + Re` beats `C`
  and therefore meets `D` in some `0 ≠ y = c + r • e`; applying `f` gives `y = r • f e`.

This is the standard argument, but note that it never mentions an abstract injective hull: it
builds the hull of `D` *inside* `M`.  Consequently:

* **`IsClosedSubmodule.exists_isCompl_of_injective`** — a closed (= complement, = maximal
  essential extension) submodule of an injective module is a direct summand, hence
  (`IsClosedSubmodule.injective`) an injective module.  This is the ingredient whose absence
  previously blocked `P19.symmetric` and `T89` (both since closed).
* **`exists_isCompl_isEssentialIn_of_injective`** — *Eckmann–Schopf inside `M`*: every submodule
  `N` of an injective `M` is essential in a summand `E` of `M`, and `E` is injective; that `E` is
  an injective hull of `N`.
* **`isCSRing_of_injective`** — a left self-injective ring is left CS (condition C1 of
  `P92`/`P109`/`P110`).  This is what `T89` was waiting on.

## Existence, uniqueness, and uniform modules

`IsInjectiveHull ι` packages "`ι : A →ₗ[R] E` is injective, `E` is an injective module, and
`range ι` is essential in `E`".  On top of it:

* **`exists_isInjectiveHull`** — *every* module has an injective hull.  Mathlib's
  `EnoughInjectives (ModuleCat.{u} R)` supplies an embedding into *some* injective module
  (repackaged as `exists_injective_embedding`), and the relative construction above turns that
  into a hull.
* **`IsInjectiveHull.linearEquiv`** — Eckmann–Schopf uniqueness: any two injective hulls of `A`
  are isomorphic **over `A`**.

`IsUniformModule` is the uniform condition (nonzero, and every nonzero submodule is essential);
`isUniformModule_of_isIndecomposableModule` is "indecomposable injective ⟹ uniform" and
`isIndecomposableModule_of_isEssential_isUniformModule` is the converse ("a module with an
essential uniform submodule — e.g. an injective hull of a uniform module — is indecomposable").
`TauCeti.IsIndecomposableModule` is the indecomposability predicate.
-/

@[expose] public section

namespace DartLean

universe u



section Injectivity

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Injectivity of a module transports along a linear equivalence.

Both modules are pinned to `R`'s own universe `u`: `Module.Injective R A`'s `out` field only
quantifies test objects in `A`'s universe, so transporting along `e : A ≃ₗ[R] B` forces the two
universes to coincide.  (Generalized from `T89.injective_of_linearEquiv`, which had the same
statement for `A B` submodules of `R`.) -/
theorem injective_of_linearEquiv {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (e : A ≃ₗ[R] B) (h : Module.Injective R A) : Module.Injective R B :=
  h.of_leftInverse (e.symm : B →ₗ[R] A) (e : A →ₗ[R] B) fun b => e.apply_symm_apply b

/-- **A direct summand of an injective module is injective.**

Given `f : X ↪ Y` and `g : X →ₗ[R] ↥D`, push `g` into `M` along `D.subtype`, extend to `Y` by
injectivity of `M`, then project back onto `D` along `D'`. -/
theorem injective_of_isCompl (hM : Module.Injective R M) {D D' : Submodule R M}
    (h : IsCompl D D') : Module.Injective R D :=
  hM.of_leftInverse D.subtype (D.projectionOnto D' h) fun x =>
    Submodule.projectionOnto_apply_left h x

/-- **A module split into two injective summands is injective.**

Given `f : X ↪ Y` and `g : X →ₗ[R] M`, extend the two components `π_D ∘ g` and `π_{D'} ∘ g`
separately by injectivity of `D` and `D'` and add the results; the two projections of a
complementary pair sum to the identity (`Submodule.projection_add_projection_eq_self`). -/
theorem injective_of_isCompl_of_injective {D D' : Submodule R M} (h : IsCompl D D')
    (hD : Module.Injective R D) (hD' : Module.Injective R D') : Module.Injective R M := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h₁, hh₁⟩ := hD.out f hf (D.projectionOnto D' h ∘ₗ g)
  obtain ⟨h₂, hh₂⟩ := hD'.out f hf (D'.projectionOnto D h.symm ∘ₗ g)
  refine ⟨D.subtype ∘ₗ h₁ + D'.subtype ∘ₗ h₂, fun x ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, hh₁ x, hh₂ x,
    Submodule.coe_subtype, Submodule.coe_projectionOnto_apply]
  exact Submodule.projection_add_projection_eq_self h (g x)

/-- **An injective submodule is a direct summand.**

The identity of `↥I` extends along `I.subtype : ↥I ↪ M` to a retraction `ρ : M →ₗ[R] ↥I`, and `I`
is then complemented by `ker ρ`. -/
theorem exists_isCompl_of_injective {I : Submodule R M} (hI : Module.Injective R I) :
    ∃ I' : Submodule R M, IsCompl I I' := by
  obtain ⟨ρ, hρ⟩ := hI.out I.subtype I.injective_subtype LinearMap.id
  exact ⟨LinearMap.ker ρ, LinearMap.isCompl_of_proj (fun x ↦ hρ x)⟩

/-- An **essential direct summand is everything**: if `E` is essential and complemented, its
complement meets it trivially, hence is `⊥`. -/
theorem eq_top_of_isCompl_of_isEssential {E E' : Submodule R M} (h : IsCompl E E')
    (hess : IsEssential E) : E = ⊤ := by
  have hE' : E' = ⊥ := by
    by_contra hne
    exact hess E' hne (disjoint_iff.mp h.disjoint)
  have := h.sup_eq_top
  rwa [hE', sup_bot_eq] at this

end Injectivity

section Hull

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Zorn: every submodule has a **maximal** complement.  (`exists_disjoint_sup_essential` in
`DartLean/Slop/Injectivity/Essential.lean` runs the same argument but keeps only the essentiality
    of `L ⊔ C`; the
construction below needs maximality itself.) -/
theorem exists_ker_eq_isEssentialIn_range (hM : Module.Injective R M) {D C : Submodule R M}
    (hC : Maximal (fun C' => Disjoint D C') C) :
    ∃ f : M →ₗ[R] M, (∀ x ∈ D, f x = x) ∧ LinearMap.ker f = C ∧
      IsEssentialIn D (LinearMap.range f) := by
  have hdisj : Disjoint D C := hC.1
  -- `(d, c) ↦ d + c` embeds `D × C` in `M`, because `D ⊓ C = ⊥`.
  have hinj : Function.Injective (D.subtype.coprod C.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨d, c⟩ h
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at h
    have hd : (d : M) ∈ D ⊓ C := ⟨d.property, by
      rw [show (d : M) = -(c : M) from eq_neg_of_add_eq_zero_left h]; exact neg_mem c.property⟩
    have hd0 : (d : M) = 0 := by simpa using hdisj.le_bot hd
    have hc0 : (c : M) = 0 := by rw [hd0, zero_add] at h; exact h
    simp [Prod.ext_iff, Subtype.ext_iff, hd0, hc0]
  obtain ⟨f, hf⟩ := hM.out (D.subtype.coprod C.subtype) hinj (D.subtype ∘ₗ LinearMap.fst R D C)
  have hfD : ∀ x ∈ D, f x = x := fun x hx => by simpa using hf (⟨x, hx⟩, 0)
  have hfC : ∀ x ∈ C, f x = 0 := fun x hx => by simpa using hf (0, ⟨x, hx⟩)
  have hCle : C ≤ LinearMap.ker f := fun x hx => by simp [LinearMap.mem_ker, hfC x hx]
  have hker : LinearMap.ker f = C := by
    refine le_antisymm (hC.2 ?_ hCle) hCle
    change Disjoint D (LinearMap.ker f)
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxD, hxk⟩
    rw [Submodule.mem_bot, ← hfD x hxD]
    exact hxk
  refine ⟨f, hfD, hker, ⟨fun x hx => ⟨x, hfD x hx⟩, ?_⟩⟩
  intro K hKrange hK0 hcon
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨e, he⟩ := hKrange hxK
  -- `e ∉ C`, else `x = f e = 0`.
  have heC : e ∉ C := fun hmem => hx0 (by rw [← he, hfC e hmem])
  -- so `C ⊔ R·e` strictly beats `C`, hence is no longer disjoint from `D`.
  have hnd : D ⊓ (C ⊔ Submodule.span R {e}) ≠ ⊥ := by
    intro hc
    exact heC (hC.2 (disjoint_iff.mpr hc) le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)))
  obtain ⟨y, ⟨hyD, hyS⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hnd
  obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.mp hyS
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  -- applying `f` to `y = c + r • e` gives `y = r • x ∈ D ⊓ K`.
  have hy : c + r • e = r • x := by
    rw [← hfD _ hyD, map_add, hfC c hc, map_smul, he, zero_add]
  refine hy0 ?_
  have hmem : r • x ∈ D ⊓ K := ⟨hy ▸ hyD, K.smul_mem r hxK⟩
  rw [hcon, Submodule.mem_bot] at hmem
  rw [hy, hmem]

/-- **A closed submodule of an injective module is a direct summand.**

`D` closed means it has no proper essential extension in `M`, and
`exists_ker_eq_isEssentialIn_range` exhibits `D` as essential in `range f`; so `range f = D`,
`f` is idempotent, and `M = D ⊕ ker f`.

This ("complement submodules of an injective module are injective") was the single missing
ingredient that blocked `P19.symmetric`, now closed. -/
theorem IsClosedSubmodule.exists_isCompl_of_injective (hM : Module.Injective R M)
    {D : Submodule R M} (hD : IsClosedSubmodule D) : ∃ D' : Submodule R M, IsCompl D D' := by
  obtain ⟨C, hC⟩ := _root_.DartLean.exists_maximal_disjoint D
  obtain ⟨f, hfD, _, hess⟩ := exists_ker_eq_isEssentialIn_range hM hC
  have hrange : LinearMap.range f = D := hD _ hess
  have hmem : ∀ x, f x ∈ D := fun x => hrange ▸ LinearMap.mem_range_self f x
  refine ⟨LinearMap.ker (LinearMap.codRestrict D f hmem), LinearMap.isCompl_of_proj fun x => ?_⟩
  ext
  simpa using hfD x x.property

/-- A closed submodule of an injective module is an **injective module**. -/
theorem IsClosedSubmodule.injective (hM : Module.Injective R M) {D : Submodule R M}
    (hD : IsClosedSubmodule D) : Module.Injective R D :=
  let ⟨_, h⟩ := hD.exists_isCompl_of_injective hM
  injective_of_isCompl hM h

/-- **Eckmann–Schopf, relative form: injective hulls exist inside an injective module.**

Every submodule `N` of an injective module `M` is essential in a submodule `E` which is closed, a
direct summand of `M`, and an injective module — i.e. `E` is an injective hull of `N`, realized
inside `M`.

This is exactly "an injective module is a CS (extending) module". -/
theorem exists_isCompl_isEssentialIn_of_injective (hM : Module.Injective R M)
    (N : Submodule R M) :
    ∃ E : Submodule R M, IsEssentialIn N E ∧ IsClosedSubmodule E ∧
      (∃ E' : Submodule R M, IsCompl E E') ∧ Module.Injective R E := by
  obtain ⟨E, hNE, hEclosed⟩ := exists_isEssentialIn_isClosedSubmodule N
  obtain ⟨E', hE'⟩ := hEclosed.exists_isCompl_of_injective hM
  exact ⟨E, hNE, hEclosed, ⟨E', hE'⟩, injective_of_isCompl hM hE'⟩

/-- **A left self-injective ring is left CS** — condition (C1) of `P92` (continuous), `P109`
(quasi-continuous) and `P110` (CS).  This is `exists_isCompl_isEssentialIn_of_injective` at
`M = R`. -/
theorem isCSRing_of_injective {R : Type u} [Ring R] (h : Module.Injective R R) : IsCSRing R :=
  fun N => by
    obtain ⟨E, hNE, _, hsum, _⟩ := exists_isCompl_isEssentialIn_of_injective h N
    exact ⟨E, hsum, hNE⟩

end Hull

/-! ### The injective hull as a predicate, and its uniqueness -/

section IsInjectiveHull

variable {R : Type u} [Ring R]

/-- `ι : A →ₗ[R] E` exhibits `E` as an **injective hull** (injective envelope) of `A`: `ι` is
injective, `E` is an injective module, and `A` sits essentially inside `E`. -/
structure IsInjectiveHull {A E : Type u} [AddCommGroup A] [Module R A] [AddCommGroup E]
    [Module R E] (ι : A →ₗ[R] E) : Prop where
  /-- The structural map is injective. -/
  injective_map : Function.Injective ι
  /-- The ambient module is injective. -/
  injective_module : Module.Injective R E
  /-- The image is an essential submodule. -/
  essential_range : IsEssential (LinearMap.range ι)

/-- Our `IsInjectiveHull` is Tau Ceti's `TauCeti.IsInjectiveEnvelope`. -/
theorem isInjectiveHull_iff_tc {A E : Type u} [AddCommGroup A] [Module R A] [AddCommGroup E]
    [Module R E] {ι : A →ₗ[R] E} : IsInjectiveHull ι ↔ TauCeti.IsInjectiveEnvelope ι :=
  ⟨fun h => ⟨h.injective_module, h.injective_map, h.essential_range.to_tc⟩,
    fun h => ⟨h.injective, h.moduleInjective, h.isEssential_range.to_dartLean⟩⟩

/-- The injective hull realized inside an injective module: if `N ≤ E ≤ M` with `N` essential in
`E` and `E` a summand of the injective module `M`, then `Submodule.inclusion : ↥N →ₗ[R] ↥E`
exhibits `↥E` as an injective hull of `↥N`. -/
theorem isInjectiveHull_inclusion {M : Type u} [AddCommGroup M] [Module R M]
    {N E : Submodule R M} (hNE : IsEssentialIn N E) (hE : Module.Injective R E) :
    IsInjectiveHull (Submodule.inclusion hNE.le) where
  injective_map := Submodule.inclusion_injective _
  injective_module := hE
  essential_range := by
    rw [Submodule.range_inclusion]
    exact hNE.isEssential_comap_subtype

/-- **Every submodule of an injective module has an injective hull inside it.** -/
theorem exists_isInjectiveHull_of_injective {M : Type u} [AddCommGroup M] [Module R M]
    (hM : Module.Injective R M) (N : Submodule R M) :
    ∃ (E : Submodule R M) (hNE : IsEssentialIn N E),
      (∃ E' : Submodule R M, IsCompl E E') ∧ IsInjectiveHull (Submodule.inclusion hNE.le) := by
  obtain ⟨E, hNE, _, hsum, hEinj⟩ := exists_isCompl_isEssentialIn_of_injective hM N
  exact ⟨E, hNE, hsum, isInjectiveHull_inclusion hNE hEinj⟩

/-- Precomposing an injective hull with an isomorphism is again an injective hull. -/
theorem IsInjectiveHull.comp_linearEquiv {A B E : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E] {ι : A →ₗ[R] E}
    (h : IsInjectiveHull ι) (σ : B ≃ₗ[R] A) : IsInjectiveHull (ι ∘ₗ (σ : B →ₗ[R] A)) where
  injective_map := h.injective_map.comp σ.injective
  injective_module := h.injective_module
  essential_range := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact h.essential_range

/-- **Eckmann–Schopf uniqueness: the injective hull is unique up to isomorphism over `A`.**

Extend `ι₂` along `ι₁` to `h : E₁ →ₗ[R] E₂` (`E₂` is injective, `ι₁` is injective).  Then `ker h`
meets the essential `range ι₁` trivially, so `h` is injective; `range h` is therefore isomorphic
to the injective `E₁`, hence a direct summand of `E₂`; and it contains `range ι₂`, which is
essential, so `range h = ⊤`. -/
theorem IsInjectiveHull.linearEquiv {A E₁ E₂ : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] {ι₁ : A →ₗ[R] E₁}
    {ι₂ : A →ₗ[R] E₂} (h₁ : IsInjectiveHull ι₁) (h₂ : IsInjectiveHull ι₂) :
    ∃ e : E₁ ≃ₗ[R] E₂, ∀ a, e (ι₁ a) = ι₂ a := by
  obtain ⟨e, he⟩ := TauCeti.IsInjectiveEnvelope.exists_linearEquiv
    (isInjectiveHull_iff_tc.mp h₁) (isInjectiveHull_iff_tc.mp h₂)
  exact ⟨e, fun a => by simpa using LinearMap.congr_fun he a⟩

end IsInjectiveHull

/-! ### Absolute existence: every module has an injective hull -/

section Existence

variable {R : Type u} [Ring R]

open CategoryTheory in
/-- **Every module embeds in an injective module.**  Mathlib has this only categorically, as
`EnoughInjectives (ModuleCat.{u} R)` (available because `Small.{u} R` holds for `R : Type u`);
this transports it back across `Module.injective_iff_injective_object` and
`ModuleCat.mono_iff_injective`. -/
theorem exists_injective_embedding (A : Type u) [AddCommGroup A] [Module R A] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (ι : A →ₗ[R] E),
      Function.Injective ι ∧ Module.Injective R E := by
  let X : ModuleCat.{u} R := ModuleCat.of R A
  let E : ModuleCat.{u} R := Injective.under X
  refine ⟨E, inferInstance, inferInstance, (Injective.ι X).hom, ?_, ?_⟩
  · rw [← ModuleCat.mono_iff_injective]
    infer_instance
  · rw [Module.injective_iff_injective_object, ModuleCat.of_coe]
    infer_instance

/-- **Eckmann–Schopf: every module has an injective hull.**  Embed `A` in an injective module `W`
(`exists_injective_embedding`), then take the injective hull of `range ι` inside `W`
(`exists_isCompl_isEssentialIn_of_injective`).

Together with `IsInjectiveHull.linearEquiv` (uniqueness) this is the full injective-envelope
theorem. -/
theorem exists_isInjectiveHull (A : Type u) [AddCommGroup A] [Module R A] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (ι : A →ₗ[R] E), IsInjectiveHull ι := by
  obtain ⟨E, _, _, ι, h⟩ := TauCeti.exists_isInjectiveEnvelope R A
  exact ⟨E, _, _, ι, isInjectiveHull_iff_tc.mpr h⟩

end Existence

/-! ### Uniform modules -/

section Uniform

variable (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

/-- A module is **uniform** if it is nonzero and every nonzero submodule is essential
(equivalently: any two nonzero submodules meet nontrivially). -/
def IsUniformModule : Prop :=
  Nontrivial M ∧ ∀ N : Submodule R M, N ≠ ⊥ → IsEssential N

variable {R M}

/-- **An indecomposable injective module is uniform.**

If `0 ≠ K` were disjoint from some `0 ≠ N`, the injective hull of `K` inside `M` would be a
nonzero proper direct summand: nonzero because it contains `K`, proper because `K` is essential
in it while `K ⊓ N = ⊥`. -/
theorem isUniformModule_of_isIndecomposableModule (hM : Module.Injective R M)
    (h : TauCeti.IsIndecomposableModule R M) : IsUniformModule R M := by
  refine ⟨h.nontrivial, fun N hN K hK hcon => ?_⟩
  obtain ⟨E, hKE, _, ⟨E', hE'⟩, _⟩ := exists_isCompl_isEssentialIn_of_injective hM K
  have hEne : E ≠ ⊥ := fun hc => hK (le_bot_iff.mp (hc ▸ hKE.le))
  have hE'bot : E' = ⊥ := (h.eq_bot_or_eq_bot hE').resolve_left hEne
  have hEtop : E = ⊤ := by
    have := hE'.sup_eq_top
    rwa [hE'bot, sup_bot_eq] at this
  -- `K` is then essential in all of `M`, contradicting `K ⊓ N = ⊥` with `N ≠ ⊥`.
  exact hKE.2 N (by rw [hEtop]; exact le_top) hN (by rwa [inf_comm] at hcon)

/-- **The injective hull of a uniform module is indecomposable.**  (Converse direction of
`isUniformModule_of_isIndecomposableModule`, for an injective module in which some uniform
submodule is essential.) -/
theorem isIndecomposableModule_of_isEssential_isUniformModule [Nontrivial M]
    {N : Submodule R M} (hess : IsEssential N) (huni : IsUniformModule R N) :
    TauCeti.IsIndecomposableModule R M := by
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun P Q hPQ => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hP, hQ⟩ := hcon
  -- `N` meets both summands; those two intersections are nonzero submodules of `↥N`.
  have hne : ∀ {S : Submodule R M}, N ⊓ S ≠ ⊥ → Submodule.comap N.subtype S ≠ ⊥ := by
    intro S hS
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hS
    exact (Submodule.ne_bot_iff _).mpr
      ⟨⟨x, hx.1⟩, hx.2, fun hc => hx0 (Submodule.coe_eq_zero.mpr hc)⟩
  obtain ⟨z, ⟨hzP, hzQ⟩, hz0⟩ :=
    (Submodule.ne_bot_iff _).mp (huni.2 _ (hne (hess P hP)) _ (hne (hess Q hQ)))
  have hzM : (z : M) ∈ P ⊓ Q := ⟨hzP, hzQ⟩
  exact hz0 (Submodule.coe_eq_zero.mp (by simpa using hPQ.disjoint.le_bot hzM))

end Uniform

end DartLean
