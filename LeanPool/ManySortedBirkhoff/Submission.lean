/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ManySortedBirkhoff.Counterexample
public import LeanPool.ManySortedBirkhoff.Monadic
public import LeanPool.ManySortedBirkhoff.Variety
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CategoryTheory Limits LeanPool.ManySortedBirkhoff LeanPool.ManySortedBirkhoff.SortTheory

public theorem problem_birkhoff_iff_isUnionStable.{u} :
    ∀ {R : Type u} [SmallCategory R] [HasFiniteProducts R] {I : Type u} {b : I → R}
      {P : ObjectProperty (R ⥤ Type u)}, IsBirkhoffClass P → IsBase b →
      ((∀ M, (P M ↔ IsModel M ∧
        ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g)) ↔
        IsUnionStable P) :=
  birkhoff_iff_isUnionStable

public theorem problem_birkhoff_finite.{u} :
    ∀ {R : Type u} [SmallCategory R] [HasFiniteProducts R] {I : Type u} {b : I → R}
      {P : ObjectProperty (R ⥤ Type u)} [Finite I], IsBirkhoffClass P → IsBase b →
      ∀ M : R ⥤ Type u, (P M ↔ IsModel M ∧
        ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g) :=
  birkhoff_finite

public theorem problem_birkhoff_one_sort.{u} :
    ∀ {R : Type u} [SmallCategory R] [HasFiniteProducts R] {P : ObjectProperty (R ⥤ Type u)},
      IsBirkhoffClass P → ∀ x : R,
      (∀ r : R, ∃ (n : ℕ) (p : Fin n → (r ⟶ x)), Nonempty (IsLimit (Fan.mk r p))) →
      ∀ M : R ⥤ Type u, (P M ↔ IsModel M ∧
        ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g) :=
  birkhoff_one_sort

public theorem problem_SortTheory_birkhoff_fails_infinitely_many_sorts :
    IsBirkhoffClass smallClass ∧
      (∀ {r s : SortTheory} (f g : r ⟶ s), IsEquation smallClass f g → f = g) ∧
      IsModel boolModel ∧ ¬ smallClass boolModel :=
  SortTheory.birkhoff_fails_infinitely_many_sorts

public theorem problem_birkhoff_quotient_models_isEquivalence.{u} :
    ∀ {R : Type u} [SmallCategory R] [HasFiniteProducts R] {I : Type u} {b : I → R}
      {P : ObjectProperty (R ⥤ Type u)}, IsBirkhoffClass P → IsBase b →
      Finite I ∨ IsUnionStable P →
      HasFiniteProducts (QuotientTheory P) ∧
      PreservesFiniteProducts (Quotient.functor (IsEquation P)) ∧
      Function.Bijective (Quotient.functor (IsEquation P)).obj ∧
      (Quotient.functor (IsEquation P)).Full ∧
      ∃ h, (P.lift ((IsModel (R := QuotientTheory P)).ι ⋙
        (Functor.whiskeringLeft R (QuotientTheory P) (Type u)).obj
          (Quotient.functor (IsEquation P))) h).IsEquivalence :=
  birkhoff_quotient_models_isEquivalence

public theorem problem_reflection_of_isStableClass.{u} :
    ∀ {R : Type u} [SmallCategory R] [HasFiniteProducts R] {P : ObjectProperty (R ⥤ Type u)},
      IsStableClass P → ∀ M : R ⥤ Type u, IsModel M →
      ∃ (Q : R ⥤ Type u) (π : M ⟶ Q), P Q ∧ (∀ r, Function.Surjective (π.app r)) ∧
        ∀ (N : R ⥤ Type u) (φ : M ⟶ N), P N → ∃! ψ : Q ⟶ N, π ≫ ψ = φ :=
  reflection_of_isStableClass

public theorem problem_baseValues_monadic.{u} :
    ∀ {R : Type u} [SmallCategory R] {I : Type u} {b : I → R} [HasFiniteProducts R],
      IsBase b → (baseValues b).IsRightAdjoint ∧ Nonempty (MonadicRightAdjoint (baseValues b)) :=
  baseValues_monadic

public theorem problem_birkhoff_monadic.{u} :
    ∀ {R : Type u} [SmallCategory R] {I : Type u} {b : I → R}
      {P : ObjectProperty (R ⥤ Type u)} [HasFiniteProducts R] (hP : IsBirkhoffClass P),
      IsBase b → (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint ∧
        Nonempty (MonadicRightAdjoint (ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b)) :=
  birkhoff_monadic
