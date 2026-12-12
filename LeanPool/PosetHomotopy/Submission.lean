/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PosetHomotopy.FiniteSpace.BeatPoint
public import LeanPool.PosetHomotopy.FiniteSpace.Core
public import LeanPool.PosetHomotopy.FiniteSpace.Fence
public import LeanPool.PosetHomotopy.OrderComplex.FixedPoints
public import LeanPool.PosetHomotopy.OrderComplex.Prism
public import LeanPool.PosetHomotopy.SubgroupComplex.Basic
public import LeanPool.PosetHomotopy.SubgroupComplex.Brown
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_homotopic_iff_eqvGen.{u_1, u_2} :
    ∀ {X : Type u_1} {Y : Type u_2} [TopologicalSpace X]
      [TopologicalSpace Y] [Finite X] [Finite Y] (f g : C(X, Y)),
      f.Homotopic g ↔
        Relation.EqvGen
          (fun (f₁ f₂ : C(X, Y)) ↦
            ∀ (x : X), Specializes.{u_2} (X := Y) ((f₁ : X → Y) x : Y) ((f₂ : X → Y) x : Y))
          f g :=
  _root_.LeanPool.PosetHomotopy.homotopic_iff_eqvGen

public theorem problem_exists_retraction_of_isBeatPoint.{u_1} :
    ∀ {X : Type u_1} [TopologicalSpace X] [T0Space X] [Finite X] (x : X),
      LeanPool.PosetHomotopy.IsBeatPoint (P := Specialization X)
          ((Specialization.toEquiv : X → Specialization X) x : Specialization X) →
        ∃ (r : C(X, { y : X // y ≠ x })),
          (∀ (y : { y : X // y ≠ x }), (r : X → { y : X // y ≠ x }) (↑y : X) = y) ∧
            (ContinuousMap.comp
                  { toFun := Subtype.val (p := fun (y : X) ↦ y ≠ x),
                    continuous_toFun := continuous_subtype_val (p := fun (y : X) ↦ y ≠ x) :
                    C({ y : X // y ≠ x }, X) }
                  r).HomotopicRel
              (ContinuousMap.id X) {y : X | y ≠ x} :=
  _root_.LeanPool.PosetHomotopy.exists_retraction_of_isBeatPoint

public theorem problem_exists_homeomorph_of_homotopyEquiv.{u_1, u_2} :
    ∀ {X : Type u_1} {Y : Type u_2} [TopologicalSpace X]
      [TopologicalSpace Y] [Finite X] [T0Space X] [Finite Y] [T0Space Y],
      (∀ (x : Specialization X), ¬LeanPool.PosetHomotopy.IsBeatPoint x) →
        (∀ (y : Specialization Y), ¬LeanPool.PosetHomotopy.IsBeatPoint y) →
          ∀ (e : ContinuousMap.HomotopyEquiv X Y),
            ∃ (h : X ≃ₜ Y), Eq (α := X → Y) (⇑h : X → Y) (⇑e.toFun : X → Y) :=
  _root_.LeanPool.PosetHomotopy.exists_homeomorph_of_homotopyEquiv

public theorem problem_exists_fixedPoint_of_contractibleSpace.{u_1, u_3} :
    ∀ {X : Type u_1} [TopologicalSpace X] {G : Type u_3} [Group G]
      [MulAction G X] [ContinuousConstSMul G X] [Finite X] [T0Space X]
      [ContractibleSpace X], ∃ (x : X), ∀ (g : G), g • x = x :=
  _root_.LeanPool.PosetHomotopy.exists_fixedPoint_of_contractibleSpace

public theorem problem_homotopic_realizationMap_of_le.{u, v} :
    ∀ {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
      [DecidableEq Q] {f g : P →o Q},
      f ≤ g →
        (PreAbstractSimplicialComplex.SimplicialMap.realizationMap
              (TauCeti.AbstractSimplicialComplex.orderComplexMap f)).Homotopic
          (PreAbstractSimplicialComplex.SimplicialMap.realizationMap
            (TauCeti.AbstractSimplicialComplex.orderComplexMap g)) :=
  _root_.LeanPool.PosetHomotopy.homotopic_realizationMap_of_le

public theorem problem_contractibleSpace_of_conical.{u} :
    ∀ {P : Type u} [Preorder P] (x₀ : P) (f : P →o P),
      (∀ (x : P), x ≤ (f : P → P) x) →
        (∀ (x : P), x₀ ≤ (f : P → P) x) →
          ContractibleSpace.{u}
            (TauCeti.AbstractSimplicialComplex.orderComplex P).Realization :=
  _root_.LeanPool.PosetHomotopy.contractibleSpace_of_conical

public theorem problem_chainEulerChar_modEq_of_fixedPoints.{u, v} :
    ∀ {P : Type v} {T : Type u} [Group P] [PartialOrder T]
      [MulAction P T],
      (∀ (g : P) (x y : T), x ≤ y → g • x ≤ g • y) →
        ∀ [Finite P] [Finite T],
          (∀ (Q : Subgroup P),
              Q ≠ ⊥ →
                LeanPool.PosetHomotopy.chainEulerChar.{u} { x : T // ∀ g ∈ Q, g • x = x } =
                  1) →
            LeanPool.PosetHomotopy.chainEulerChar T ≡ 1 [ZMOD (↑(Nat.card P) : ℤ)] :=
  _root_.LeanPool.PosetHomotopy.chainEulerChar_modEq_of_fixedPoints

public theorem problem_contractibleSpace_of_normal.{u} :
    ∀ {G : Type u} [Group G] {p : ℕ} (N : Subgroup G) [N.Normal],
      N ≠ ⊥ →
        IsPGroup.{u} p ↥N →
          ContractibleSpace.{u}
            (AbstractSimplicialComplex.Realization (ι :=
              LeanPool.PosetHomotopy.PSubgroupPoset G p)
              (TauCeti.AbstractSimplicialComplex.orderComplex
                (LeanPool.PosetHomotopy.PSubgroupPoset G p))) :=
  _root_.LeanPool.PosetHomotopy.contractibleSpace_of_normal

public theorem problem_contractibleSpace_withUpperSet_iff.{u} :
    ∀ {G : Type u} [Group G] {p : ℕ} [Finite G],
      ContractibleSpace.{u}
          (Topology.WithUpperSet (LeanPool.PosetHomotopy.PSubgroupPoset G p)) ↔
        ∃ (N : Subgroup G), N.Normal ∧ N ≠ ⊥ ∧ IsPGroup.{u} p ↥N :=
  _root_.LeanPool.PosetHomotopy.contractibleSpace_withUpperSet_iff

public theorem problem_eulerChar_pSubgroupPoset_modEq.{u} :
    ∀ {G : Type u} [Group G] {p : ℕ} [Finite G] [Fact (Nat.Prime p)],
      LeanPool.PosetHomotopy.chainEulerChar.{u}
          (LeanPool.PosetHomotopy.PSubgroupPoset G p) ≡
        1 [ZMOD (↑(HPow.hPow (β := ℕ) p (((Nat.card G).factorization : ℕ → ℕ) p : ℕ)) : ℤ)] :=
  _root_.LeanPool.PosetHomotopy.eulerChar_pSubgroupPoset_modEq
