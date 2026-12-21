/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Database of Ring Theory property 000075 -/

@[expose] public section

universe u

namespace DartLean

/-- Restriction of scalars along a ring isomorphism `φ : R ≃+* S` does not change *which* additive
subgroups of an `S`-module `M` are submodules: an `R`-submodule for the pulled-back action
`r • m = φ r • m` is literally the same subset as an `S`-submodule. This packages that as an order
isomorphism between the two submodule lattices. -/
def compHomSubmoduleOrderIso {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (M : Type*) [AddCommGroup M] [Module S M] :
    letI : Module R M := Module.compHom M φ.toRingHom
    Submodule R M ≃o Submodule S M :=
  letI : Module R M := Module.compHom M φ.toRingHom
  { toFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun s _ hm => by
          have := N.smul_mem (φ.symm s) hm
          simpa [HSMul.hSMul, SMul.smul] using this }
    invFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun r _ hm => N.smul_mem (φ r) hm }
    left_inv := fun N => by ext x; rfl
    right_inv := fun N => by ext x; rfl
    map_rel_iff' := Iff.rfl }

/-- The order isomorphism of `compHomSubmoduleOrderIso` is the identity on underlying subsets. -/
theorem mem_compHomSubmoduleOrderIso {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (M : Type*) [AddCommGroup M] [Module S M]
    (N : letI : Module R M := Module.compHom M φ.toRingHom; Submodule R M) (x : M) :
    x ∈ compHomSubmoduleOrderIso φ M N ↔ x ∈ N :=
  Iff.rfl

/-- DART `PROP_000075` ("V ring", Villamayor ring): *the Jacobson radical of every module is zero*.

The Jacobson radical of a module is spelled out here directly (`Ring.jacobson` is for the ring
itself) as the infimum of the maximal submodules, using the
generic order-theoretic `IsCoatom` on the complete lattice `Submodule R M`:
`sInf {N : Submodule R M | IsCoatom N} = ⊥`.

**Handedness.** DART states this on the right ("the Jacobson radical of every right module is
zero") and marks `symmetric : false`. Per this project's left-handed convention we formalize the
*left* version, i.e. Mathlib's default `Module R M`. So `P75.left R` is "`R` is a left V ring"
and `P75.right R` (= the predicate on `Rᵐᵒᵖ`) is DART's stated right-handed version.

**Universe restriction (not a deviation).** "Every module" is quantified only over modules
`M : Type u` living in the *same* universe as `R`, since a `RingProperty`'s `toPred` must be a
`Prop` in a fixed universe. This loses nothing: `P75.sInf_coatoms_eq_bot_of_small`
(below) proves that the `Type u` condition forces zero
radical for modules in *every* universe, via Villamayor's characterization — simple modules over a
V ring are injective (`P75.baer_of_simple`), and a nonzero `x ∈ M` generates `R ⧸ ann x`, which
lives in `Type u`, so a map to a simple quotient extends to `M` by Baer's criterion. So `P75`
agrees with DART's universe-unrestricted wording.

**Empty-coatom edge case.** If `M` has no maximal submodules the set of coatoms is empty and
`sInf ∅ = ⊤` in a complete lattice, so the condition demands `⊤ = ⊥` in `Submodule R M`, i.e.
`M = 0`. That is exactly the right reading, and no special-casing is needed: over a V ring every
nonzero module *does* have maximal submodules (having zero radical, it embeds in a product of
simple modules), so the empty-coatom situation only arises for `M = 0`, where `⊤ = ⊥` holds and
the condition is satisfied. Conversely a module with no maximal submodules and `M ≠ 0` — e.g. `ℚ`
over `ℤ` — correctly *falsifies* the property, matching the fact that `ℤ` is not a V ring. -/
@[dart_property]
def P75 : RingProperty.{u} where
  toPred R := ∀ (M : Type u) [AddCommGroup M] [Module R M],
    sInf {N : Submodule R M | IsCoatom N} = ⊥
  well_defined {R S} _ _ φ h := by
    intro M _ _
    let _ : Module R M := Module.compHom M φ.toRingHom
    let e := compHomSubmoduleOrderIso φ M
    have hR : sInf {N : Submodule R M | IsCoatom N} = ⊥ := h M
    rw [Submodule.eq_bot_iff] at hR ⊢
    intro x hx
    refine hR x ?_
    rw [Submodule.mem_sInf] at hx ⊢
    intro N hN
    have hmem : x ∈ e N := hx (e N) (e.isCoatom_iff N |>.mpr hN)
    exact (mem_compHomSubmoduleOrderIso φ M N x).mp hmem

section

universe v w

/-- An order isomorphism between complete lattices carries "`sInf` of coatoms is `⊥`" to the same
statement on the other side. -/
theorem P75.sInf_coatoms_transport {L : Type*} {L' : Type*} [CompleteLattice L]
    [CompleteLattice L'] (e : L ≃o L') (h : sInf {a : L | IsCoatom a} = ⊥) :
    sInf {b : L' | IsCoatom b} = ⊥ := by
  have himg : e '' {a : L | IsCoatom a} = {b : L' | IsCoatom b} := by
    ext b
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact e.isCoatom_iff a |>.mpr ha
    · intro hb; exact ⟨e.symm b, e.isCoatom_iff (e.symm b) |>.mp (by simpa using hb), by simp⟩
  have hmap : e (sInf {a : L | IsCoatom a}) = sInf {b : L' | IsCoatom b} := by
    rw [OrderIso.map_sInf, ← sInf_image, himg]
  rw [h, e.map_bot] at hmap
  exact hmap.symm

/-- **Villamayor, simple modules are injective.** If every module `M : Type v` over `R : Type v`
has zero Jacobson radical, then every simple `R`-module `Q` (in *any* universe) satisfies Baer's
criterion. Given a nonzero `g : I →ₗ[R] Q` on a left ideal `I`, with kernel `K`, apply the
hypothesis to `R ⧸ K` (a module in `R`'s own universe) to find a maximal submodule `L'` missing the
class of some `y ∈ I` with `g y ≠ 0`; then `φ : R → (R ⧸ K) ⧸ L'` restricts on `I` to a surjection
onto a simple module with the same kernel `K` as `g`, so `g` factors through it and `φ` extends. -/
theorem P75.baer_of_simple {R : Type v} [Ring R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    {Q : Type*} [AddCommGroup Q] [Module R Q] [IsSimpleModule R Q] : Module.Baer R Q := by
  intro I g
  by_cases hg : g = 0
  · exact ⟨0, fun x hx => by simp [hg]⟩
  obtain ⟨y, hy⟩ : ∃ y : I, g y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (LinearMap.ext hcon)
  have hgs : Function.Surjective g := LinearMap.surjective_of_ne_zero hg
  set K : Submodule R I := LinearMap.ker g with hK
  set K' : Submodule R R := K.map I.subtype with hK'
  have hyK' : (Submodule.Quotient.mk (y : R) : R ⧸ K') ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, hK', Submodule.mem_map]
    rintro ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    subst this
    exact hy hz
  have hrad := h (R ⧸ K')
  obtain ⟨L', hL', hyL'⟩ : ∃ L' : Submodule R (R ⧸ K'), IsCoatom L' ∧
      (Submodule.Quotient.mk (y : R) : R ⧸ K') ∉ L' := by
    by_contra hcon
    push Not at hcon
    apply hyK'
    have hmem : (Submodule.Quotient.mk (y : R) : R ⧸ K') ∈ sInf {N : Submodule R (R ⧸ K') |
        IsCoatom N} := Submodule.mem_sInf.mpr fun N hN => hcon N hN
    rw [hrad] at hmem
    exact (Submodule.mem_bot R).mp hmem
  have : IsSimpleModule R ((R ⧸ K') ⧸ L') := isSimpleModule_iff_isCoatom.mpr hL'
  set φ : R →ₗ[R] (R ⧸ K') ⧸ L' := L'.mkQ ∘ₗ K'.mkQ with hφ
  set φI : I →ₗ[R] (R ⧸ K') ⧸ L' := φ ∘ₗ I.subtype with hφI
  have hφIy : φI y ≠ 0 := by
    simp only [hφI, hφ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hyL'
  have hφI0 : φI ≠ 0 := fun h0 => hφIy (by rw [h0]; rfl)
  have hφIs : Function.Surjective φI := LinearMap.surjective_of_ne_zero hφI0
  have hKle : K ≤ LinearMap.ker φI := by
    intro z hz
    simp only [LinearMap.mem_ker, hφI, hφ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply]
    have : (Submodule.Quotient.mk (z : R) : R ⧸ K') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hz)
    rw [this]
    rfl
  have hKc : IsCoatom K := LinearMap.isCoatom_ker_of_surjective hgs
  have hle : LinearMap.ker φI ≤ LinearMap.ker g := by
    rcases hKc.le_iff.mp hKle with htop | heq
    · exact absurd (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker φI))
        hφIy
    · exact heq.le
  set ψ : ((R ⧸ K') ⧸ L') →ₗ[R] Q :=
    (LinearMap.ker φI).liftQ g hle ∘ₗ (φI.quotKerEquivOfSurjective hφIs).symm.toLinearMap
    with hψ
  refine ⟨ψ ∘ₗ φ, fun x hx => ?_⟩
  have hx' : φ x = φI ⟨x, hx⟩ := rfl
  rw [LinearMap.comp_apply, hx', hψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- **Every module over a V-ring has zero radical, in every universe.** If every module in `R`'s
own universe has zero Jacobson radical, then so does every `R`-module `M` in an arbitrary universe:
for `x ≠ 0` in `M`, the cyclic module `R x ≅ R ⧸ ann x` lives in `R`'s universe, so it has a simple
quotient `S` (also in `R`'s universe) in which `x` survives; `S` is injective (Baer's criterion,
`P75.baer_of_simple`), so `R x → S` extends to `M → S`, whose kernel is a maximal submodule of `M`
missing `x`. -/
theorem P75.sInf_coatoms_eq_bot_of_small {R : Type v} [Ring R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    (M : Type*) [AddCommGroup M] [Module R M] :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  set φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x with hφ
  set I : Submodule R R := LinearMap.ker φ with hI
  have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ I) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, hI, LinearMap.mem_ker, hφ,
      LinearMap.toSpanSingleton_apply, one_smul]
    exact hx0
  have hrad := h (R ⧸ I)
  obtain ⟨L', hL', h1L'⟩ : ∃ L' : Submodule R (R ⧸ I), IsCoatom L' ∧
      (Submodule.Quotient.mk (1 : R) : R ⧸ I) ∉ L' := by
    by_contra hcon
    push Not at hcon
    apply h1
    have hmem : (Submodule.Quotient.mk (1 : R) : R ⧸ I) ∈ sInf {N : Submodule R (R ⧸ I) |
        IsCoatom N} := Submodule.mem_sInf.mpr fun N hN => hcon N hN
    rw [hrad] at hmem
    exact (Submodule.mem_bot R).mp hmem
  have : IsSimpleModule R ((R ⧸ I) ⧸ L') := isSimpleModule_iff_isCoatom.mpr hL'
  set g : LinearMap.range φ →ₗ[R] (R ⧸ I) ⧸ L' :=
    L'.mkQ ∘ₗ φ.quotKerEquivRange.symm.toLinearMap with hg
  obtain ⟨G, hG⟩ := (P75.baer_of_simple h (Q := (R ⧸ I) ⧸ L')).extension_property
    (LinearMap.range φ).subtype (Submodule.injective_subtype _) g
  have hxr : x ∈ LinearMap.range φ := ⟨1, by simp [hφ]⟩
  have hGx : G x = g ⟨x, hxr⟩ := by
    have := LinearMap.congr_fun hG ⟨x, hxr⟩
    simpa using this
  have hgx : g ⟨x, hxr⟩ ≠ 0 := by
    have he : φ.quotKerEquivRange.symm ⟨x, hxr⟩ = Submodule.Quotient.mk (1 : R) := by
      rw [LinearEquiv.symm_apply_eq]
      ext
      rw [LinearMap.quotKerEquivRange_apply_mk]
      simp [hφ]
    rw [hg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, Ne, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h1L'
  have hG0 : G ≠ 0 := fun h0 => hgx (by rw [← hGx, h0]; rfl)
  have hGc : IsCoatom (LinearMap.ker G) :=
    LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero hG0)
  have hxk : x ∈ LinearMap.ker G := (Submodule.mem_sInf.mp hx) _ hGc
  exact hgx (hGx ▸ LinearMap.mem_ker.mp hxk)

/-- **Easy direction** (big → small): if every module in the bigger universe over `ULift R` has
zero Jacobson radical, so does every module in `R`'s own universe over `R`. Given `M' : Type v`,
apply the hypothesis to `ULift.{w} M' : Type (max v w)` (an `R`-module, pulled back to a
`ULift R`-module along `ULift.ringEquiv`), then transport the conclusion back down along the
composite order isomorphism: (1) `compHomSubmoduleOrderIso` (pullback along `ULift.ringEquiv`
does not change which subsets are submodules), and (2) `ULift.moduleEquiv : ULift M' ≃ₗ[R] M'`
(the "layer" of `ULift` on the module itself is order-isomorphism-transparent). -/
theorem P75.ulift_to_small {R : Type v} [Ring R]
    (h : ∀ (M : Type (max v w)) [AddCommGroup M] [Module (ULift.{w} R) M],
      sInf {N : Submodule (ULift.{w} R) M | IsCoatom N} = ⊥) :
    ∀ (M' : Type v) [AddCommGroup M'] [Module R M'],
      sInf {N : Submodule R M' | IsCoatom N} = ⊥ := by
  intro M' _ _
  set φ : ULift.{w} R ≃+* R := ULift.ringEquiv with hφ
  let _ : Module (ULift.{w} R) (ULift.{w} M') :=
    Module.compHom (ULift.{w} M') (φ : ULift.{w} R →+* R)
  have hbig := h (ULift.{w} M')
  set e1 := compHomSubmoduleOrderIso φ (ULift.{w} M') with he1
  set e2 := Submodule.orderIsoMapComap (ULift.moduleEquiv : ULift.{w} M' ≃ₗ[R] M') with he2
  exact P75.sInf_coatoms_transport (e1.trans e2) hbig

/-- `P75` (V ring) is invariant under `ULift`. The `small → big` direction uses
`P75.sInf_coatoms_eq_bot_of_small` (the `Type v` condition already forces zero radical for modules
in every universe, via "simple modules are injective"), transported along
`ULift.ringEquiv.symm`. -/
theorem P75.ulift_iff : RingPropertyULifts.{v, w} P75 P75 := fun {R : Type v} [Ring R] => by
  constructor
  · exact P75.ulift_to_small
  · intro h M _ _
    set φ : R ≃+* ULift.{w} R := ULift.ringEquiv.symm with hφ
    let _ : Module R M := Module.compHom M (φ : R →+* ULift.{w} R)
    exact P75.sInf_coatoms_transport (compHomSubmoduleOrderIso φ M)
      (P75.sInf_coatoms_eq_bot_of_small h M)

end

end DartLean
