/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CategoryTheoryToolkit.AdjunctionIdempotent
public import LeanPool.CategoryTheoryToolkit.RepResFunctor
public import LeanPool.CategoryTheoryToolkit.SemiCartesianSquare
public import LeanPool.CategoryTheoryToolkit.SubobjectMapFullyFaithful
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_idempotent_tfae.{v₁, v₂, u₁, u₂} :
    ∀ {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁, u₁} C]
      [CategoryTheory.Category.{v₂, u₂} D]
      {L : CategoryTheory.Functor.{v₁, v₂, u₁, u₂} C D}
      {R : CategoryTheory.Functor.{v₂, v₁, u₂, u₁} D C}
      (adj : CategoryTheory.Adjunction.{v₁, v₂, u₁, u₂} L R),
      List.TFAE
        (List.cons.{0}
          (∀ (Y : D),
            CategoryTheory.IsIso.{v₁, u₁} (X :=
              CategoryTheory.Functor.obj.{v₁, v₁, u₁, u₁}
                (CategoryTheory.Functor.id.{v₁, u₁} C)
                (CategoryTheory.Functor.obj.{v₂, v₁, u₂, u₁} R Y))
              (CategoryTheory.NatTrans.app.{v₁, v₁, u₁, u₁}
                (CategoryTheory.Adjunction.unit.{v₁, v₂, u₁, u₂} adj)
                (CategoryTheory.Functor.obj.{v₂, v₁, u₂, u₁} R Y)))
          (List.cons.{0}
            (∀ (Y : D),
              CategoryTheory.IsIso.{v₁, u₁}
                (CategoryTheory.Functor.map.{v₂, v₁, u₂, u₁} R
                  (CategoryTheory.NatTrans.app.{v₂, v₂, u₂, u₂}
                    (CategoryTheory.Adjunction.counit.{v₁, v₂, u₁, u₂} adj) Y)))
            (List.cons.{0}
              (∀ (X : C),
                CategoryTheory.IsIso.{v₂, u₂} (X :=
                  CategoryTheory.Functor.obj.{v₂, v₂, u₂, u₂}
                    (CategoryTheory.Functor.comp.{v₂, v₁, v₂, u₂, u₁, u₂} R L)
                    (CategoryTheory.Functor.obj.{v₁, v₂, u₁, u₂} L X))
                  (CategoryTheory.NatTrans.app.{v₂, v₂, u₂, u₂}
                    (CategoryTheory.Adjunction.counit.{v₁, v₂, u₁, u₂} adj)
                    (CategoryTheory.Functor.obj.{v₁, v₂, u₁, u₂} L X)))
              (List.cons.{0}
                (∀ (X : C),
                  CategoryTheory.IsIso.{v₂, u₂}
                    (CategoryTheory.Functor.map.{v₁, v₂, u₁, u₂} L
                      (CategoryTheory.NatTrans.app.{v₁, v₁, u₁, u₁}
                        (CategoryTheory.Adjunction.unit.{v₁, v₂, u₁, u₂} adj) X)))
                List.nil.{0})))) :=
  _root_.CategoryTheory.Adjunction.idempotent_tfae

public theorem problem_isEquivalence_resFunctor_iff.{u, v₁, v₂} :
    ∀ {k : Type u} [CommRing.{u} k] {G : Type v₁} {H : Type v₂}
      [Group.{v₁} G] [Group.{v₂} H] [Nontrivial.{u} k]
      (f : MonoidHom.{v₂, v₁} H G),
      CategoryTheory.Functor.IsEquivalence.{max (max u v₁) v₂, max (max u v₁) v₂,
            max (max (u + 1) (v₁ + 1)) (v₂ + 1), max (max (u + 1) (v₁ + 1)) (v₂ + 1)}
          (C := Rep.{max u v₁ v₂, u, v₁} k G) (Rep.resFunctor.{max u v₁ v₂, u, v₁, v₂} f) ↔
        Function.Bijective.{v₂ + 1, v₁ + 1} (α := H) (β := G) (⇑f : H → G) :=
  _root_.Rep.isEquivalence_resFunctor_iff

public theorem problem_isSemiCartesian_iff_exists_factorisation.{v, u} :
    ∀ {C : Type u} [CategoryTheory.Category.{v, u} C]
      [CategoryTheory.Abelian.{v, u} C] {a a₁ a₂ b : C}
      {α₁ : Quiver.Hom.{v, u} a a₁} {α₂ : Quiver.Hom.{v, u} a a₂}
      {β₁ : Quiver.Hom.{v, u} a₁ b} {β₂ : Quiver.Hom.{v, u} a₂ b}
      (sq : CategoryTheory.CommSq.{v, u} α₁ α₂ β₁ β₂),
      CategoryTheory.CommSq.IsSemiCartesian.{v, u} sq ↔
        ∃ (p₀ : C) (p₁ : C) (α' : Quiver.Hom.{v, u} p₀ p₁) (u₀ : Quiver.Hom.{v, u} a p₀) (u₁
          : Quiver.Hom.{v, u} a₁ p₁) (v₀ : Quiver.Hom.{v, u} p₀ a₂) (v₁ :
          Quiver.Hom.{v, u} p₁ b),
          CategoryTheory.IsPushout.{v, u} α₁ u₀ u₁ α' ∧
            CategoryTheory.IsPullback.{v, u} α' v₀ v₁ β₂ ∧
              Eq.{v + 1} (CategoryTheory.CategoryStruct.comp.{v, u} u₀ v₀) α₂ ∧
                Eq.{v + 1} (CategoryTheory.CategoryStruct.comp.{v, u} u₁ v₁) β₁ :=
  _root_.CategoryTheory.CommSq.isSemiCartesian_iff_exists_factorisation

public theorem problem_faithful_of_injective_subobjectMap.{v₁, v₂, u₁, u₂} :
    ∀ {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂}
      [CategoryTheory.Category.{v₂, u₂} D] [CategoryTheory.Limits.HasEqualizers C]
      (F : CategoryTheory.Functor.{v₁, v₂, u₁, u₂} C D) [F.PreservesMonomorphisms]
      [CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingParallelPair F],
      (∀ (X : C), Function.Injective (F.subobjectMap X)) → F.Faithful :=
  _root_.CategoryTheory.Functor.faithful_of_injective_subobjectMap

public theorem problem_reflectsIsomorphisms_of_injective_subobjectMap.{v₁, v₂, u₁, u₂} :
    ∀ {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂}
      [CategoryTheory.Category.{v₂, u₂} D] [CategoryTheory.Limits.HasEqualizers C]
      (F : CategoryTheory.Functor.{v₁, v₂, u₁, u₂} C D) [F.PreservesMonomorphisms]
      [CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingParallelPair F],
      (∀ (X : C), Function.Injective (F.subobjectMap X)) → F.ReflectsIsomorphisms :=
  _root_.CategoryTheory.Functor.reflectsIsomorphisms_of_injective_subobjectMap

public theorem problem_full_of_bijective_subobjectMap.{v₁, v₂, u₁, u₂} :
    ∀ {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂}
      [CategoryTheory.Category.{v₂, u₂} D] [CategoryTheory.Limits.HasEqualizers C]
      (F : CategoryTheory.Functor.{v₁, v₂, u₁, u₂} C D) [F.PreservesMonomorphisms]
      [CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingParallelPair F]
      [CategoryTheory.Limits.HasBinaryProducts C]
      [CategoryTheory.Limits.PreservesLimitsOfShape
        (CategoryTheory.Discrete CategoryTheory.Limits.WalkingPair) F],
      (∀ (X : C), Function.Bijective (F.subobjectMap X)) → F.Full :=
  _root_.CategoryTheory.Functor.full_of_bijective_subobjectMap
