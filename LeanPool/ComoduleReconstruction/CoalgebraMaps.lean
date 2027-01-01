/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.TwoVariables
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Functors over the forgetful functor are coalgebra maps

Let `C` and `D` be coalgebras over a field `k`. A family of `D`-coactions on the spaces underlying
the finite-dimensional `C`-comodules, natural in the comodule, comes from a unique coalgebra map
`C → D` (`naturalCoactionEquiv`). Hence a functor from the finite-dimensional `C`-comodules to the
finite-dimensional `D`-comodules, together with an isomorphism between its composite with the
forgetful functor and the forgetful functor, is the corestriction along a unique coalgebra map
(`existsUnique_corestrict_iso`).

The same holds in two variables: a natural coaction of a coalgebra `E` on the spaces `M ⊗ N`, for
`M` a `C`-comodule and `N` a `D`-comodule, comes from a unique coalgebra map `C ⊗ D → E`
(`naturalCoactionEquiv₂`).
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

universe u v w x

attribute [local instance] externalTensor

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]
variable {E : Type x} [AddCommGroup E] [Module k E] [Coalgebra k E]

/-! ### One variable -/

variable (k C D) in
/-- A natural family of `D`-coactions `M → M ⊗ D` on the finite-dimensional `C`-comodules. -/
@[ext]
structure NaturalCoaction where
  /-- The coactions, as a natural family. -/
  family : NaturalFamily k C D
  /-- Each coaction is coassociative. -/
  coassoc : ∀ (M : FGComoduleCat.{u, v, v} k C) (m : M),
    TensorProduct.assoc k M D D ((family.val M).rTensor D (family.val M m)) =
      Coalgebra.comul.lTensor M (family.val M m)
  /-- Each coaction is counital. -/
  counit : ∀ (M : FGComoduleCat.{u, v, v} k C) (m : M),
    Coalgebra.counit.lTensor M (family.val M m) = m ⊗ₜ[k] (1 : k)

/-- The contractions with `s : C → D` are coassociative exactly when `s` is compatible with the
comultiplications. -/
theorem coactAlong_coassoc_iff (s : C →ₗ[k] D) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (m : M),
      TensorProduct.assoc k M D D ((coactAlong M s).rTensor D (coactAlong M s m)) =
        Coalgebra.comul.lTensor M (coactAlong M s m)) ↔
      TensorProduct.map s s ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ s := by
  rw [← coactAlong_eq_iff]
  refine forall_congr' fun M => ?_
  rw [LinearMap.ext_iff]
  exact forall_congr' fun m => by rw [assoc_rTensor_coactAlong, lTensor_coactAlong]

/-- The contractions with `s : C → D` are counital exactly when `s` is compatible with the
counits. -/
theorem coactAlong_counit_iff (s : C →ₗ[k] D) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (m : M),
      Coalgebra.counit.lTensor M (coactAlong M s m) = m ⊗ₜ[k] (1 : k)) ↔
      Coalgebra.counit ∘ₗ s = Coalgebra.counit := by
  rw [← coactAlong_eq_iff]
  refine forall_congr' fun M => ?_
  rw [LinearMap.ext_iff]
  exact forall_congr' fun m => by rw [lTensor_coactAlong, coactAlong_counit]

namespace NaturalCoaction

theorem coactAlong_symm (ρ : NaturalCoaction k C D) (M : FGComoduleCat.{u, v, v} k C) :
    coactAlong M (naturalFamilyEquiv.symm ρ.family) = ρ.family.val M :=
  coactAlong_naturalFamilyEquiv_symm ρ.family M

/-- The coalgebra map of a natural coaction. -/
noncomputable def toCoalgHom (ρ : NaturalCoaction k C D) : C →ₗc[k] D where
  toLinearMap := naturalFamilyEquiv.symm ρ.family
  counit_comp := (coactAlong_counit_iff _).mp fun M m => by
    rw [ρ.coactAlong_symm]
    exact ρ.counit M m
  map_comp_comul := (coactAlong_coassoc_iff _).mp fun M m => by
    rw [ρ.coactAlong_symm]
    exact ρ.coassoc M m

variable (k C D) in
/-- The natural coaction obtained by corestriction along a coalgebra map. -/
noncomputable def ofCoalgHom (f : C →ₗc[k] D) : NaturalCoaction k C D where
  family := naturalFamilyEquiv f.toLinearMap
  coassoc := (coactAlong_coassoc_iff _).mpr f.map_comp_comul
  counit := (coactAlong_counit_iff _).mpr f.counit_comp

end NaturalCoaction

/-- **Reconstruction of coalgebra maps.** The natural `D`-coactions on the finite-dimensional
`C`-comodules are the coalgebra maps `f : C → D`, by `m ↦ ∑ m₀ ⊗ f(m₁)`. -/
noncomputable def naturalCoactionEquiv : (C →ₗc[k] D) ≃ NaturalCoaction k C D where
  toFun := NaturalCoaction.ofCoalgHom k C D
  invFun := NaturalCoaction.toCoalgHom
  left_inv f := CoalgHom.linearMapOfClass_injective
    (naturalFamilyEquiv.symm_apply_apply f.toLinearMap)
  right_inv ρ := NaturalCoaction.ext (naturalFamilyEquiv.apply_symm_apply ρ.family)

theorem naturalCoactionEquiv_family (f : C →ₗc[k] D) (M : FGComoduleCat.{u, v, v} k C) :
    (naturalCoactionEquiv f).family.val M = coactAlong M f.toLinearMap := rfl

/-- Two coalgebra maps are equal if they define the same corestricted coactions. -/
theorem coalgHom_ext_coactAlong {f g : C →ₗc[k] D}
    (h : ∀ M : FGComoduleCat.{u, v, v} k C,
      coactAlong M f.toLinearMap = coactAlong M g.toLinearMap) : f = g :=
  CoalgHom.linearMapOfClass_injective ((coactAlong_eq_iff _ _).mp h)

/-- The coaction of a corestricted comodule is the contraction with the coalgebra map. -/
theorem corestrict_coact_eq (f : C →ₗc[k] D) (M : FGComoduleCat.{u, v, v} k C) :
    coact (R := k) (C := D) (M := (FGComoduleCat.corestrict f).obj M) =
      coactAlong M f.toLinearMap := rfl

section Functor

variable (F : FGComoduleCat.{u, v, v} k C ⥤ FGComoduleCat.{u, w, v} k D)
variable (e : F ⋙ forget₂ (FGComoduleCat.{u, w, v} k D) (SemimoduleCat.{v} k) ≅
  forget₂ (FGComoduleCat.{u, v, v} k C) (SemimoduleCat.{v} k))

/-- The linear equivalence between the spaces underlying `F(M)` and `M` given by an isomorphism of
functors to vector spaces. -/
noncomputable def fibreEquiv (M : FGComoduleCat.{u, v, v} k C) : F.obj M ≃ₗ[k] M :=
  (e.app M).toLinearEquivₛ

theorem fibreEquiv_toLinearMap (M : FGComoduleCat.{u, v, v} k C) :
    (fibreEquiv F e M).toLinearMap = (e.hom.app M).hom := rfl

theorem fibreEquiv_naturality {M N : FGComoduleCat.{u, v, v} k C} (f : M ⟶ N) (m : F.obj M) :
    fibreEquiv F e N ((F.map f).hom.toLinearMap m) = f.hom.toLinearMap (fibreEquiv F e M m) :=
  LinearMap.congr_fun (congrArg SemimoduleCat.Hom.hom (e.hom.naturality f)) m

/-- The `D`-coaction on `M` transported from `F(M)`. -/
noncomputable def transportedCoact (M : FGComoduleCat.{u, v, v} k C) : M →ₗ[k] M ⊗[k] D :=
  transportCoact (C := D) (fibreEquiv F e M)

theorem transportedCoact_fibreEquiv (M : FGComoduleCat.{u, v, v} k C) (m : F.obj M) :
    transportedCoact F e M (fibreEquiv F e M m) =
      (fibreEquiv F e M).toLinearMap.rTensor D (coact (R := k) (C := D) m) := by
  rw [transportedCoact, transportCoact_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The `D`-coactions transported from the comodules `F(M)`, as a natural coaction. -/
noncomputable def coactionOfFunctor : NaturalCoaction k C D where
  family := ⟨transportedCoact F e, fun M N f m => by
    obtain ⟨m, rfl⟩ := (fibreEquiv F e M).surjective m
    rw [← fibreEquiv_naturality, transportedCoact_fibreEquiv, transportedCoact_fibreEquiv,
      ← LinearMap.rTensor_comp_apply]
    have hc := (F.map f).hom.map_coact_apply m
    refine (congrArg ((fibreEquiv F e N).toLinearMap.rTensor D) hc).symm.trans ?_
    refine (LinearMap.rTensor_comp_apply D _ (F.map f).hom.toLinearMap _).symm.trans ?_
    congr 2
    exact LinearMap.ext fun x => fibreEquiv_naturality F e f x⟩
  coassoc M m := by
    have h := @coassoc_apply k D M _ _ _ _ _ _ (Transport (C := D) (fibreEquiv F e M)) m
    rw [transport_coact] at h
    exact h
  counit M m := by
    have h := @lTensor_counit_coact k D M _ _ _ _ _ _ (Transport (C := D) (fibreEquiv F e M)) m
    rw [transport_coact] at h
    exact h

/-- **Functors over the forgetful functor.** Let `F` be a functor from the finite-dimensional
`C`-comodules to the finite-dimensional `D`-comodules and `e` an isomorphism between its composite
with the forgetful functor to vector spaces and the forgetful functor. There is a unique coalgebra
map `f : C → D` such that `e` lifts to an isomorphism from `F` to the corestriction along `f`. -/
theorem existsUnique_corestrict_iso :
    ∃! f : C →ₗc[k] D, ∃ α : F ≅ FGComoduleCat.corestrict f,
      ∀ M, (forget₂ (FGComoduleCat.{u, w, v} k D) (SemimoduleCat.{v} k)).map (α.hom.app M) =
        e.hom.app M := by
  have hf : ∀ M : FGComoduleCat.{u, v, v} k C,
      coactAlong M (coactionOfFunctor F e).toCoalgHom.toLinearMap = transportedCoact F e M :=
    (coactionOfFunctor F e).coactAlong_symm
  refine ⟨(coactionOfFunctor F e).toCoalgHom, ?_, ?_⟩
  · refine ⟨NatIso.ofComponents (fun M => FGComoduleCat.isoOfLinearEquiv
      (N := (FGComoduleCat.corestrict (coactionOfFunctor F e).toCoalgHom).obj M)
      (fibreEquiv F e M) ?_) ?_, fun M => rfl⟩
    · refine LinearMap.ext fun m => ?_
      refine (transportedCoact_fibreEquiv F e M m).symm.trans ?_
      rw [← hf]
      rfl
    · intro M N f
      apply ObjectProperty.hom_ext
      apply Comodule.Hom.toLinearMap_injective
      exact LinearMap.ext fun m => fibreEquiv_naturality F e f m
  · rintro g ⟨α, hα⟩
    refine coalgHom_ext_coactAlong fun M => LinearMap.ext fun m => ?_
    rw [hf]
    obtain ⟨m, rfl⟩ := (fibreEquiv F e M).surjective m
    rw [transportedCoact_fibreEquiv]
    have h : (α.hom.app M).hom.toLinearMap = (fibreEquiv F e M).toLinearMap :=
      congrArg SemimoduleCat.Hom.hom (hα M)
    have hc := (α.hom.app M).hom.map_coact_apply m
    rw [← Comodule.Hom.coe_toLinearMap, h] at hc
    exact hc.symm

end Functor

/-! ### Two variables -/

variable (k C D E) in
/-- A natural family of `E`-coactions on the spaces `M ⊗ N`, for `M` a finite-dimensional
`C`-comodule and `N` a finite-dimensional `D`-comodule. -/
@[ext]
structure NaturalCoaction₂ where
  /-- The coactions, as a natural family. -/
  family : NaturalFamily₂ k C D E
  /-- Each coaction is coassociative. -/
  coassoc : ∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D)
    (t : M ⊗[k] N),
    TensorProduct.assoc k (M ⊗[k] N) E E ((family.val M N).rTensor E (family.val M N t)) =
      Coalgebra.comul.lTensor (M ⊗[k] N) (family.val M N t)
  /-- Each coaction is counital. -/
  counit : ∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D)
    (t : M ⊗[k] N), Coalgebra.counit.lTensor (M ⊗[k] N) (family.val M N t) = t ⊗ₜ[k] (1 : k)

theorem externalCoactAlong_coassoc_iff (s : C ⊗[k] D →ₗ[k] E) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D) (t : M ⊗[k] N),
      TensorProduct.assoc k (M ⊗[k] N) E E ((externalCoactAlong M N s).rTensor E
        (externalCoactAlong M N s t)) =
          Coalgebra.comul.lTensor (M ⊗[k] N) (externalCoactAlong M N s t)) ↔
      TensorProduct.map s s ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ s := by
  rw [← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun t => ?_
  rw [externalCoactAlong, assoc_rTensor_coactAlong, lTensor_coactAlong]
  rfl

theorem externalCoactAlong_counit_iff (s : C ⊗[k] D →ₗ[k] E) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D) (t : M ⊗[k] N),
      Coalgebra.counit.lTensor (M ⊗[k] N) (externalCoactAlong M N s t) = t ⊗ₜ[k] (1 : k)) ↔
      Coalgebra.counit ∘ₗ s = Coalgebra.counit := by
  rw [← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun t => ?_
  rw [externalCoactAlong, lTensor_coactAlong, externalCoactAlong, coactAlong_counit]

/-- **Reconstruction of coalgebra maps in two variables.** The natural `E`-coactions on the tensor
products `M ⊗ N` of finite-dimensional comodules over `C` and `D` are the coalgebra maps
`f : C ⊗ D → E`, by `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ f(m₁ ⊗ n₁)`. -/
noncomputable def naturalCoactionEquiv₂ : (C ⊗[k] D →ₗc[k] E) ≃ NaturalCoaction₂ k C D E where
  toFun f :=
    { family := naturalFamilyEquiv₂ f.toLinearMap
      coassoc := (externalCoactAlong_coassoc_iff _).mpr f.map_comp_comul
      counit := (externalCoactAlong_counit_iff _).mpr f.counit_comp }
  invFun ρ :=
    { toLinearMap := naturalFamilyEquiv₂.symm ρ.family
      counit_comp := (externalCoactAlong_counit_iff _).mp fun M N t => by
        rw [externalCoactAlong_naturalFamilyEquiv₂_symm]
        exact ρ.counit M N t
      map_comp_comul := (externalCoactAlong_coassoc_iff _).mp fun M N t => by
        rw [externalCoactAlong_naturalFamilyEquiv₂_symm]
        exact ρ.coassoc M N t }
  left_inv f := CoalgHom.linearMapOfClass_injective
    (naturalFamilyEquiv₂.symm_apply_apply f.toLinearMap)
  right_inv ρ := NaturalCoaction₂.ext (naturalFamilyEquiv₂.apply_symm_apply ρ.family)

theorem naturalCoactionEquiv₂_family (f : C ⊗[k] D →ₗc[k] E)
    (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D) :
    (naturalCoactionEquiv₂ f).family.val M N = externalCoactAlong M N f.toLinearMap := rfl

end LeanPool.ComoduleReconstruction
