/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Modules.QuotientModuleBridge
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Injectivity along `R ↠ R ⧸ I`

For a **two-sided** ideal `I` of a ring `R`, an `R ⧸ I`-module `M` is the same thing as an
`R`-module killed by `I` (`DartLean/Slop/Modules/QuotientModuleBridge.lean`), and the two module
    structures
have the same submodules and the same linear maps.  What that file does *not* record is that the
    two structures also have the same **injectivity**:

* `Module.Baer.quotient` — `Module.Baer R M ⟹ Module.Baer (R ⧸ I) M`;
* `injective_quotient_of_injective` — hence `Module.Injective R M ⟹ Module.Injective (R ⧸ I) M`.

Only this direction is proved (it is the one that is used); the converse is false in general
(`M = R ⧸ I` itself is `R ⧸ I`-injective whenever `R ⧸ I` is semisimple, but rarely `R`-injective).

The proof is Baer's criterion transported by hand: a left ideal `J'` of `R ⧸ I` pulls back to a
left ideal `J = ker (R → (R ⧸ I) ⧸ J')`-style preimage of `R` containing `I`, an `R ⧸ I`-linear map
`J' →ₗ M` restricts to an `R`-linear map `J →ₗ M`, `Module.Baer R M` extends it to `R →ₗ[R] M`, the
extension kills `I` (because `I ≤ J` and the map is zero there), so it factors through `R ⧸ I`, and
the factorization is automatically `R ⧸ I`-linear.

Also here, for the same reason it is needed:

* `cyclicEquivQuotient` — `((R ⧸ I) ⧸ J') ≃ₗ[R] R ⧸ (preimage of `J'`)`, i.e. **every cyclic
  `R ⧸ I`-module is a cyclic `R`-module**, `R`-linearly.
-/

@[expose] public section

namespace DartLean

universe u



section Transfer

variable {R : Type u} [Ring R] {I : Ideal R} [I.IsTwoSided]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]

/-- The pullback to `R` of a left ideal of `R ⧸ I`. -/
def preimageIdeal (I : Ideal R) [I.IsTwoSided] (J' : Ideal (R ⧸ I)) : Ideal R :=
  Submodule.comap I.mkQ (J'.restrictScalars R)

@[simp] theorem mem_preimageIdeal {J' : Ideal (R ⧸ I)} {x : R} :
    x ∈ preimageIdeal I J' ↔ Ideal.Quotient.mk I x ∈ J' := Iff.rfl

theorem le_preimageIdeal (J' : Ideal (R ⧸ I)) : I ≤ preimageIdeal I J' := by
  intro x hx
  have : Ideal.Quotient.mk I x = 0 := by
    simpa using (Submodule.Quotient.mk_eq_zero I).2 hx
  simp [mem_preimageIdeal, this]

/-- **Baer's criterion transfers along `R ↠ R ⧸ I`** for modules over the quotient. -/
theorem Module.Baer.quotient (h : Module.Baer R M) : Module.Baer (R ⧸ I) M := by
  intro J' g
  set J : Ideal R := preimageIdeal I J' with hJ
  -- `g` is `R`-semilinear for the residue action.
  have key : ∀ (c : R) (y : J'), c • g y = g ((Ideal.Quotient.mk I c) • y) := by
    intro c y
    rw [smul_eq_quotient_smul (J := I) c, g.map_smul]
  -- The `R`-linear restriction of `g` to `J`.
  let φ : J →ₗ[R] M :=
    { toFun := fun x => g ⟨Ideal.Quotient.mk I x.val, x.property⟩
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg g (Subtype.ext (by simp))
      map_smul' := fun r x => by
        rw [RingHom.id_apply, key r ⟨Ideal.Quotient.mk I x.val, x.property⟩]
        exact congrArg g (Subtype.ext (by simp)) }
  obtain ⟨φ', hφ'⟩ := h J φ
  -- `φ'` kills `I`, so it factors through `R ⧸ I`.
  have hker : I ≤ LinearMap.ker φ' := by
    intro x hx
    have hxJ : x ∈ J := le_preimageIdeal J' hx
    have h0 : Ideal.Quotient.mk I x = 0 := by
      simpa using (Submodule.Quotient.mk_eq_zero I).2 hx
    have hz : (⟨Ideal.Quotient.mk I x, hxJ⟩ : J') = 0 := by apply Subtype.ext; simpa using h0
    simp only [LinearMap.mem_ker, hφ' x hxJ]
    change g ⟨Ideal.Quotient.mk I x, hxJ⟩ = 0
    rw [hz, map_zero]
  refine ⟨LinearMap.quotientOfRestrictScalars (I.liftQ φ' hker), ?_⟩
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hrJ : r ∈ J := hq
  change I.liftQ φ' hker (Submodule.Quotient.mk r) = _
  rw [Submodule.liftQ_apply, hφ' r hrJ]
  rfl

/-- **`Module.Injective` transfers along `R ↠ R ⧸ I`** for modules over the quotient: an
`R ⧸ I`-module that is injective as an `R`-module is injective as an `R ⧸ I`-module. -/
theorem injective_quotient_of_injective (h : Module.Injective R M) :
    Module.Injective (R ⧸ I) M :=
  Module.Baer.injective (Module.Baer.quotient (Module.Baer.of_injective h))

end Transfer

section Cyclic

variable {R : Type u} [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- The canonical `R`-linear surjection `R ↠ (R ⧸ I) ⧸ J'`. -/
def quotQuotMk (I : Ideal R) [I.IsTwoSided] (J' : Ideal (R ⧸ I)) : R →ₗ[R] ((R ⧸ I) ⧸ J') :=
  (J'.mkQ.restrictScalars R) ∘ₗ I.mkQ

theorem quotQuotMk_surjective (J' : Ideal (R ⧸ I)) :
    Function.Surjective (quotQuotMk I J') := by
  intro y
  obtain ⟨q, rfl⟩ := J'.mkQ_surjective y
  obtain ⟨r, rfl⟩ := I.mkQ_surjective q
  exact ⟨r, rfl⟩

theorem ker_quotQuotMk (J' : Ideal (R ⧸ I)) :
    LinearMap.ker (quotQuotMk I J') = preimageIdeal I J' := by
  ext x
  simp [quotQuotMk, preimageIdeal, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]

/-- **Every cyclic `R ⧸ I`-module is a cyclic `R`-module**, `R`-linearly: `(R ⧸ I) ⧸ J'` is
`R`-isomorphic to `R ⧸ J` for `J` the preimage of `J'`. -/
noncomputable def cyclicEquivQuotient (J' : Ideal (R ⧸ I)) :
    (R ⧸ preimageIdeal I J') ≃ₗ[R] ((R ⧸ I) ⧸ J') :=
  (Submodule.quotEquivOfEq _ _ (ker_quotQuotMk J').symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (quotQuotMk_surjective J'))

end Cyclic

end DartLean
