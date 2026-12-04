/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-! # Database of Ring Theory property 000102 -/

@[expose] public section

universe u

namespace DartLean

/-- DART `PROP_000102` ("cogenerator ring"): *the ring cogenerates its category of right
modules*, i.e. `R` regarded as a module over itself is a cogenerator of `Mod-R`.

**Which characterization.** Mathlib's nearest declaration is
`CategoryTheory.IsCoseparator` (there is no `IsCogenerator`), the abstract categorical notion
for a single object of an arbitrary category, phrased via joint monomorphism-detection by
`Hom(-, G)`. It is not set up to talk about `ModuleCat R` with `R` as the object in a way
that is usable inside a `RingProperty` — and for module categories "cogenerator" in the
ring-theory sense is the *coseparator* condition, so the names do not even line up with
DART's word. We therefore use the standard module-theoretic
criterion (Anderson–Fuller, *Rings and Categories of Modules*, §18, Prop. 18.14): a module
`C` is a cogenerator for `Mod-R` iff `Hom_R(-, C)` is faithful iff

> for every module `M` and every `m : M` with `m ≠ 0` there is `f : M →ₗ[R] C` with `f m ≠ 0`

(equivalently, every module embeds into a product of copies of `C`). Here `C = R`.

**Handedness.** DART states this for *right* modules and marks `symmetric : false`. Per this
project's left-handed convention we formalize the *left* version, i.e. Mathlib's default
`Module R M` and `M →ₗ[R] R`. So `P102.left R` is "`R` is a left cogenerator ring" and
`P102.right R` (the predicate on `Rᵐᵒᵖ`) is DART's stated right-handed version. Left and
right cogenerator rings genuinely differ, matching DART's `symmetric : false`.

**Universe restriction (not a deviation).** As in `P75`/`P148`, "every module" is
quantified only over modules `M : Type u` in the *same* universe as `R`, because a
`RingProperty`'s `toPred` must be a `Prop` for `R : Type u`. This loses nothing:
`exists_linearMap_ne_zero_of_small` (below) proves that
if `R` cogenerates its `Type u` modules it cogenerates modules in every universe — for `m ≠ 0`,
the cyclic `R ⧸ ann m` lives in `Type u` and embeds in an injective `Type u` module `E` (enough
injectives), the embedding extends to all of `M` by Baer's criterion, and `E` then maps to `R`
separating the image of `m`. (No appeal to Osofsky's theorem is needed.) So `P102` agrees with
DART's universe-unrestricted wording. -/
@[dart_property]
def P102 : RingProperty.{u} where
  toPred R := ∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M), m ≠ 0 →
    ∃ f : M →ₗ[R] R, f m ≠ 0
  well_defined {R S} _ _ φ h := by
    intro M _ _ m hm
    -- Restrict scalars along `φ` to view `M` as an `R`-module (`r • x = φ r • x`).
    let _ : Module R M := Module.compHom M φ.toRingHom
    have hsmul : ∀ (r : R) (x : M), r • x = φ r • x := fun _ _ ↦ rfl
    obtain ⟨f, hf⟩ := h M m hm
    -- Push `f : M →ₗ[R] R` forward to `φ ∘ f : M →ₗ[S] S`.
    refine ⟨{ toFun := fun x ↦ φ (f x)
              map_add' := fun x y ↦ by simp
              map_smul' := fun s x ↦ ?_ }, ?_⟩
    · have hx : (φ.symm s) • x = s • x := by rw [hsmul]; simp
      have := f.map_smul (φ.symm s) x
      rw [hx] at this
      simp only [RingHom.id_apply, this, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
    · simpa using fun hc ↦ hf (by simpa using hc)

section

universe v w
open CategoryTheory

/-- A ring that cogenerates its own-universe modules (`P102.{v}`) cogenerates modules of
*every* universe. No Osofsky / self-injectivity is needed: for `m ≠ 0` in a module `M` of any
universe, the cyclic module `R ⧸ ann(m) ≅ R·m` lives in `Type v`, so it embeds into an injective
`R`-module `E : Type v` (enough injectives in `ModuleCat.{v} R`). `E` is Baer, and Baer's
extension property is universe-heterogeneous, so the embedding extends to `g : M →ₗ[R] E` with
`g m ≠ 0`; the hypothesis applied to the small module `E` then separates `g m`. -/
theorem exists_linearMap_ne_zero_of_small {R : Type v} [Ring R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M] (m : M), m ≠ 0 →
      ∃ f : M →ₗ[R] R, f m ≠ 0)
    {M : Type u} [AddCommGroup M] [Module R M] (m : M) (hm : m ≠ 0) :
    ∃ f : M →ₗ[R] R, f m ≠ 0 := by
  set t := LinearMap.toSpanSingleton R M m
  set X := R ⧸ LinearMap.ker t
  set j : X →ₗ[R] M := (LinearMap.ker t).liftQ t le_rfl
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have hj1 : j (Submodule.Quotient.mk 1) = m := by
    exact one_smul R m
  let E := Injective.under (ModuleCat.of R X)
  let ι : X →ₗ[R] E := (Injective.ι (ModuleCat.of R X)).hom
  have hι : Function.Injective ι :=
    (ModuleCat.mono_iff_injective _).mp (Injective.ι_mono _)
  have hE : Module.Injective R E := Module.injective_module_of_injective_object R E
    (inj := Injective.injective_under (ModuleCat.of R X))
  obtain ⟨g, hg⟩ := (Module.Baer.of_injective hE).extension_property j hj ι
  have hgm : g m ≠ 0 := by
    rw [← hj1, ← LinearMap.comp_apply, hg]
    intro hc
    apply hm
    rw [← hj1, (map_eq_zero_iff ι hι).mp hc, map_zero]
  obtain ⟨f, hf⟩ := h E (g m) hgm
  exact ⟨f ∘ₗ g, hf⟩

/-- The "shrink a big-universe witness module to a small-universe one" direction of
`P102.ulift_iff`: given a small `R`-module `M` and the cogenerator property of `ULift.{w} R` for
*all* of its own modules (of the bigger universe `max v w`), apply it to `ULift.{w} M` (an
`R`-module, hence a `ULift.{w} R`-module by pulling scalars back along `ULift.ringEquiv`) and push
the resulting separating functional back down to `M →ₗ[R] R`. -/
theorem exists_linearMap_ne_zero_of_ulift {R : Type v} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M]
    (h : ∀ (M' : Type (max v w)) [AddCommGroup M'] [Module (ULift.{w} R) M'] (m' : M'), m' ≠ 0 →
      ∃ f' : M' →ₗ[ULift.{w} R] ULift.{w} R, f' m' ≠ 0)
    (m : M) (hm : m ≠ 0) : ∃ f : M →ₗ[R] R, f m ≠ 0 := by
  set φ : ULift.{w} R ≃+* R := ULift.ringEquiv with hφ
  let _ : Module (ULift.{w} R) (ULift.{w} M) := Module.compHom (ULift.{w} M) φ.toRingHom
  have hm' : (ULift.up m : ULift.{w} M) ≠ 0 := fun hc => hm (congrArg ULift.down hc)
  obtain ⟨f', hf'⟩ := h (ULift.{w} M) (ULift.up m) hm'
  have hsmul : ∀ (r : R) (x : M),
      (φ.symm r : ULift.{w} R) • (ULift.up x : ULift.{w} M) = ULift.up (r • x) := by
    intro r x
    change ULift.up (φ (φ.symm r) • x) = ULift.up (r • x)
    rw [RingEquiv.apply_symm_apply]
  have hup_add : ∀ x y : M, (ULift.up (x + y) : ULift.{w} M) = ULift.up x + ULift.up y :=
    fun _ _ => rfl
  refine ⟨{ toFun := fun x => φ (f' (ULift.up x))
            map_add' := fun x y => by rw [hup_add, map_add, map_add]
            map_smul' := fun r x => ?_ }, ?_⟩
  · change φ (f' (ULift.up (r • x))) = r * φ (f' (ULift.up x))
    rw [← hsmul, map_smul]
    change φ ((φ.symm r) * f' (ULift.up x)) = r * φ (f' (ULift.up x))
    rw [map_mul, RingEquiv.apply_symm_apply]
  · exact fun hc => hf' (φ.injective (hc.trans (map_zero φ).symm))

/-- `P102` ("cogenerator ring") is invariant under `ULift`. The grow direction goes through
`exists_linearMap_ne_zero_of_small` (cogenerating own-universe modules already cogenerates all
modules), so the universe restriction flagged in `P102`'s `Def.lean` docstring is harmless. -/
theorem P102.ulift_iff : RingPropertyULifts.{v, w} P102 P102 := fun {R : Type v} [Ring R] => by
  constructor
  · intro hbig
    change ∀ (M : Type v) [AddCommGroup M] [Module R M] (m : M), m ≠ 0 →
      ∃ f : M →ₗ[R] R, f m ≠ 0
    intro M _ _ m hm
    have hbig' : ∀ (M' : Type (max v w)) [AddCommGroup M'] [Module (ULift.{w} R) M'] (m' : M'),
        m' ≠ 0 → ∃ f' : M' →ₗ[ULift.{w} R] ULift.{w} R, f' m' ≠ 0 := hbig
    exact exists_linearMap_ne_zero_of_ulift hbig' m hm
  · intro hsmall
    change ∀ (M' : Type (max v w)) [AddCommGroup M'] [Module (ULift.{w} R) M'] (m' : M'),
      m' ≠ 0 → ∃ f' : M' →ₗ[ULift.{w} R] ULift.{w} R, f' m' ≠ 0
    have hsmall' : ∀ (M : Type v) [AddCommGroup M] [Module R M] (m : M), m ≠ 0 →
        ∃ f : M →ₗ[R] R, f m ≠ 0 := hsmall
    intro M' _ _ m' hm'
    let φ : ULift.{w} R ≃+* R := ULift.ringEquiv
    let _ : Module R M' := Module.compHom M' φ.symm.toRingHom
    obtain ⟨f, hf⟩ := exists_linearMap_ne_zero_of_small hsmall' m' hm'
    refine ⟨{ toFun := fun x => φ.symm (f x)
              map_add' := fun x y => by rw [map_add, map_add]
              map_smul' := fun c x => ?_ }, ?_⟩
    · change φ.symm (f (φ.symm (φ c) • x)) = c * φ.symm (f x)
      rw [RingEquiv.symm_apply_apply]
      change φ.symm (f ((φ c) • x)) = c * φ.symm (f x)
      rw [map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
    · exact fun hc => hf (φ.symm.injective (hc.trans (map_zero φ.symm).symm))

end

end DartLean
