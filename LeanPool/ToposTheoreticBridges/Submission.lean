/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ToposTheoreticBridges.Boolean
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ClassifyingSite
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.DiaconescuGeneral
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Examples.TorsorClassification
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Infinitary
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Quotients
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Unconditional
public import LeanPool.ToposTheoreticBridges.DeMorgan
public import LeanPool.ToposTheoreticBridges.Morita
public import LeanPool.ToposTheoreticBridges.Sites
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_moritaEquivalentCat_iff_karoubi.{u} :
    ∀ (C D : Type u) [CategoryTheory.SmallCategory C]
      [CategoryTheory.SmallCategory D],
      LeanPool.ToposTheoreticBridges.MoritaEquivalentCat C D ↔
        Nonempty.{u + 1}
          (CategoryTheory.Idempotents.Karoubi C ≌ CategoryTheory.Idempotents.Karoubi D) :=
  _root_.LeanPool.ToposTheoreticBridges.moritaEquivalentCat_iff_karoubi

public theorem problem_isBooleanTopos_presheaf_iff_isGroupoid.{u} :
    ∀ (C : Type u) [CategoryTheory.SmallCategory C],
      LeanPool.ToposTheoreticBridges.IsBooleanTopos.{u + 1, u}
          (CategoryTheory.Functor Cᵒᵖ (Type u)) ↔
        CategoryTheory.IsGroupoid C :=
  _root_.LeanPool.ToposTheoreticBridges.isBooleanTopos_presheaf_iff_isGroupoid

public theorem problem_isDeMorganTopos_presheaf_iff_rightOreCondition.{u} :
    ∀ (C : Type u) [CategoryTheory.SmallCategory C],
      LeanPool.ToposTheoreticBridges.IsDeMorganTopos.{u + 1, u}
          (CategoryTheory.Functor Cᵒᵖ (Type u)) ↔
        CategoryTheory.GrothendieckTopology.RightOreCondition C :=
  _root_.LeanPool.ToposTheoreticBridges.isDeMorganTopos_presheaf_iff_rightOreCondition

public theorem problem_exists_orderIso_ici_of_sheafEquiv.{u} :
    ∀ {C D : Type u} [CategoryTheory.SmallCategory C]
      [CategoryTheory.SmallCategory D] (J : CategoryTheory.GrothendieckTopology C)
      (K : CategoryTheory.GrothendieckTopology D)
      (e : CategoryTheory.Sheaf J (Type u) ≌ CategoryTheory.Sheaf K (Type u)),
      ∃ (φ : (↑(Set.Ici J) : Type u) ≃o (↑(Set.Ici K) : Type u)),
        ∀ (J' : (↑(Set.Ici J) : Type u)) (F : CategoryTheory.Sheaf J (Type u)),
          CategoryTheory.Presheaf.IsSheaf (↑J' : CategoryTheory.GrothendieckTopology C)
              (F.obj (P := CategoryTheory.Presheaf.IsSheaf J)) ↔
            CategoryTheory.Presheaf.IsSheaf
              (↑((φ : (↑(Set.Ici J) : Type u) → (↑(Set.Ici K) : Type u)) J') :
                CategoryTheory.GrothendieckTopology D)
              ((e.functor.obj F).obj (P := CategoryTheory.Presheaf.IsSheaf K)) :=
  _root_.LeanPool.ToposTheoreticBridges.exists_orderIso_ici_of_sheafEquiv

public theorem problem_exists_equivalence.{u₁, u₂, u} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}}
      {T : LeanPool.ClassifyingTopoi.GeometricTheory.{u, u₁, u₂} L} {C : Type u}
      [CategoryTheory.SmallCategory C] {J : CategoryTheory.GrothendieckTopology C}
      {U :
        LeanPool.ClassifyingTopoi.CatStructure.{u₁, u₂, u, u + 1} L
          (CategoryTheory.Sheaf J (Type u))}
      {C' : Type u} [CategoryTheory.SmallCategory C']
      {J' : CategoryTheory.GrothendieckTopology C'}
      {U' :
        LeanPool.ClassifyingTopoi.CatStructure.{u₁, u₂, u, u + 1} L
          (CategoryTheory.Sheaf J' (Type u))},
      LeanPool.ClassifyingTopoi.IsClassifyingSite T J U →
        LeanPool.ClassifyingTopoi.IsClassifyingSite T J' U' →
          ∃ (e : CategoryTheory.Sheaf J (Type u) ≌ CategoryTheory.Sheaf J' (Type u)),
            LeanPool.ClassifyingTopoi.CatStructure.Isomorphic (U.map e.functor) U' :=
  _root_.LeanPool.ClassifyingTopoi.IsClassifyingSite.exists_equivalence

public theorem problem_exists_isClassifyingSite.{u₁, u₂, z} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}} (T : LeanPool.ClassifyingTopoi.GeometricTheory.{max
      z u₁ u₂} L),
      ∃ (C : Type (max z u₁ u₂)) (_x : CategoryTheory.SmallCategory C) (J :
        CategoryTheory.GrothendieckTopology C) (U :
        LeanPool.ClassifyingTopoi.CatStructure L
          (CategoryTheory.Sheaf J (Type (max z u₁ u₂)))),
        LeanPool.ClassifyingTopoi.IsClassifyingSite T J U :=
  _root_.LeanPool.ClassifyingTopoi.exists_isClassifyingSite

public theorem problem_exists_quotient_topology.{u₁, u₂, u} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}}
      {T : LeanPool.ClassifyingTopoi.GeometricTheory.{u, u₁, u₂} L} {C : Type u}
      [CategoryTheory.SmallCategory C] {J : CategoryTheory.GrothendieckTopology C}
      {U :
        LeanPool.ClassifyingTopoi.CatStructure.{u₁, u₂, u, u + 1} L
          (CategoryTheory.Sheaf J (Type u))}
      {T' : LeanPool.ClassifyingTopoi.GeometricTheory.{u, u₁, u₂} L},
      T ⊆ T' →
        LeanPool.ClassifyingTopoi.IsClassifyingSite T J U →
          ∃ (J' : CategoryTheory.GrothendieckTopology C),
            J ≤ J' ∧
              LeanPool.ClassifyingTopoi.IsClassifyingSite T' J'
                (U.map
                  (CategoryTheory.Functor.comp (CategoryTheory.sheafToPresheaf J (Type u))
                    (CategoryTheory.presheafToSheaf J' (Type u)))) :=
  _root_.LeanPool.ClassifyingTopoi.IsClassifyingSite.exists_quotient_topology

public theorem problem_exists_quotient_theory.{u₁, u₂, z} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}} {T : LeanPool.ClassifyingTopoi.GeometricTheory L}
      {C : Type (max z u₁ u₂)} [CategoryTheory.SmallCategory C]
      {J : CategoryTheory.GrothendieckTopology C}
      {U :
        LeanPool.ClassifyingTopoi.CatStructure L
          (CategoryTheory.Sheaf J (Type (max z u₁ u₂)))}
      {J' : CategoryTheory.GrothendieckTopology C},
      LeanPool.ClassifyingTopoi.IsClassifyingSite T J U →
        J ≤ J' →
          ∃ (T' : LeanPool.ClassifyingTopoi.GeometricTheory L),
            T ⊆ T' ∧
              LeanPool.ClassifyingTopoi.IsClassifyingSite T' J'
                (U.map
                  (CategoryTheory.Functor.comp
                    (CategoryTheory.sheafToPresheaf J (Type (max u₁ u₂ z)))
                    (CategoryTheory.presheafToSheaf J' (Type (max u₁ u₂ z))))) :=
  _root_.LeanPool.ClassifyingTopoi.IsClassifyingSite.exists_quotient_theory

public theorem problem_exists_orderIso_quotients.{u₁, u₂, u₃, u₄, z} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}} {L' : FirstOrder.Language.{u₃, u₄}}
      {T : LeanPool.ClassifyingTopoi.GeometricTheory.{max z u₁ u₂ u₃ u₄} L}
      {T' : LeanPool.ClassifyingTopoi.GeometricTheory.{max z u₁ u₂ u₃ u₄} L'},
      LeanPool.ClassifyingTopoi.MoritaEquivalent T T' →
        ∃ Ψ : T.Quotients ≃o T'.Quotients,
          ∀ (T₁ : T.QuotientTheory) (T₂ : T'.QuotientTheory),
            Ψ (toAntisymmetrization _ T₁) = toAntisymmetrization _ T₂ →
              LeanPool.ClassifyingTopoi.MoritaEquivalent T₁.val T₂.val :=
  _root_.LeanPool.ClassifyingTopoi.MoritaEquivalent.exists_orderIso_quotients

public theorem problem_realize_toInf.{w, u₁, u₂, v} :
    ∀ {L : FirstOrder.Language.{u₁, u₂}} {M : Type v} [L.Structure M] {n : ℕ}
      (φ : LeanPool.ClassifyingTopoi.GeometricFormula.{w, u₁, u₂} L n) (x : Fin n → M),
      φ.toInf.Realize Empty.elim x ↔ φ.Realize x :=
  _root_.LeanPool.ClassifyingTopoi.GeometricFormula.realize_toInf

public theorem problem_exists_leftAdjoint_of_isLocallyFiltering.{u} :
    ∀ {C : Type u} [CategoryTheory.SmallCategory C] {D : Type u}
      [CategoryTheory.SmallCategory D] {K : CategoryTheory.GrothendieckTopology D}
      {J : CategoryTheory.GrothendieckTopology C}
      (F : CategoryTheory.Functor C (CategoryTheory.Sheaf K (Type u))),
      LeanPool.ClassifyingTopoi.IsLocallyFiltering K
          (F.comp (CategoryTheory.sheafToPresheaf K (Type u))) →
        LeanPool.ClassifyingTopoi.MapsCoversToEpimorphicFamilies (J := J) F →
          ∃ (G :
            CategoryTheory.Functor (CategoryTheory.Sheaf J (Type u))
              (CategoryTheory.Sheaf K (Type u)))
            (_ : CategoryTheory.Limits.PreservesFiniteLimits G),
            G.IsLeftAdjoint ∧
              Nonempty.{u + 1}
                (CategoryTheory.Functor.comp CategoryTheory.yoneda
                    (CategoryTheory.Functor.comp (CategoryTheory.presheafToSheaf J (Type u))
                      G) ≅
                  F) :=
  _root_.LeanPool.ClassifyingTopoi.exists_leftAdjoint_of_isLocallyFiltering

public theorem problem_isClassifyingSite_genericTorsor.{u} :
    ∀ (G : Type u) [Group G],
      LeanPool.ClassifyingTopoi.IsClassifyingSite (LeanPool.ClassifyingTopoi.torsorTheory G)
        (C := CategoryTheory.AsSmall (CategoryTheory.SingleObj G)) ⊥
        (LeanPool.ClassifyingTopoi.genericTorsor G) :=
  _root_.LeanPool.ClassifyingTopoi.isClassifyingSite_genericTorsor
