/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ManySortedBirkhoff.Models
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Range

/-!
# Infinitely many sorts: a class of models which is not defined by equations

For an algebraic theory with infinitely many sorts, a class of models stable under products,
submodels and quotients need not be defined by equations. The example is the theory without
operations on a sequence of sorts: `SortTheory` is the opposite of the category of finite sets over
`ℕ`, its models are the sequences of sets `(A_n)`, and the class is that of the sequences such that
one of the `A_n` is empty or all the `A_n` have at most one element (`smallClass`). It satisfies
only the trivial equations, and it does not contain the constant sequence with value a set with two
elements.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Functor

namespace LeanPool.ManySortedBirkhoff

noncomputable section

/-- The objects `X_{a(0)} × ⋯ × X_{a(k-1)}` of the theory of the sequences of objects `X_n`: the
finite sequences of integers. -/
structure SortTheory : Type where
  /-- the length of the sequence -/
  len : ℕ
  /-- the sequence -/
  sort : Fin len → ℕ

namespace SortTheory

/-- An arrow `X_{a(0)} × ⋯ × X_{a(k-1)} ⟶ X_{b(0)} × ⋯ × X_{b(l-1)}` is a map `φ` from the indices
of `b` to those of `a` with `a ∘ φ = b`. -/
@[ext]
structure Hom (r s : SortTheory) : Type where
  /-- the map -/
  map : Fin s.len → Fin r.len
  /-- the compatibility with the sorts -/
  w : ∀ i, r.sort (map i) = s.sort i

instance : SmallCategory SortTheory where
  Hom := Hom
  id r := ⟨id, fun _ => rfl⟩
  comp f g := ⟨fun i => f.map (g.map i), fun i => (f.w _).trans (g.w i)⟩

/-- The base object `X_n`. -/
def base (n : ℕ) : SortTheory := ⟨1, fun _ => n⟩

/-- The projections of `X_{a(0)} × ⋯ × X_{a(k-1)}`. -/
def proj (r : SortTheory) (i : Fin r.len) : r ⟶ base (r.sort i) :=
  Hom.mk (fun _ => i) (fun _ => rfl)

/-- The object `a` is the product of the `X_{a(i)}`: `SortTheory` is a theory with base objects the
`X_n`. -/
def isLimitProj (r : SortTheory) : IsLimit (Fan.mk r r.proj) :=
  Fan.IsLimit.mk _
    (fun s => Hom.mk (fun i => (s.proj i).map (0 : Fin 1)) (fun i => (s.proj i).w (0 : Fin 1)))
    (fun s i => Hom.ext (funext fun j : Fin 1 => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl))
    (fun s m hm => Hom.ext (funext fun i =>
      congrFun (congrArg Hom.map (hm i)) (0 : Fin 1)))

section Products

variable {n : ℕ} (X : Fin n → SortTheory)

/-- The bijection of the indices of the concatenated sequence with those of the sequences. -/
def prodEquiv : (Σ j : Fin n, Fin (X j).len) ≃ Fin (Fintype.card (Σ j : Fin n, Fin (X j).len)) :=
  Fintype.equivFin _

/-- The product of a finite family of objects: the concatenated sequence. -/
def prodFan : Fan X :=
  Fan.mk (⟨_, fun i => (X ((prodEquiv X).symm i).1).sort ((prodEquiv X).symm i).2⟩ : SortTheory)
    (fun j => Hom.mk (fun i => prodEquiv X ⟨j, i⟩) (fun i => by
      change (X ((prodEquiv X).symm (prodEquiv X ⟨j, i⟩)).1).sort _ = _
      rw [Equiv.symm_apply_apply]))

/-- The concatenated sequence is the product. -/
def isLimitProdFan : IsLimit (prodFan X) :=
  Fan.IsLimit.mk _
    (fun s => Hom.mk (fun i => (s.proj ((prodEquiv X).symm i).1).map ((prodEquiv X).symm i).2)
      (fun i => (s.proj ((prodEquiv X).symm i).1).w ((prodEquiv X).symm i).2))
    (fun s j => Hom.ext (funext fun i =>
      congrArg (fun q : Σ j, Fin (X j).len => (s.proj q.1).map q.2)
        ((prodEquiv X).symm_apply_apply ⟨j, i⟩)))
    (fun s m hm => Hom.ext (funext fun i => by
      obtain ⟨⟨j, i⟩, rfl⟩ := (prodEquiv X).surjective i
      refine (congrFun (congrArg Hom.map (hm j)) i).trans ?_
      exact (congrArg (fun q : Σ j, Fin (X j).len => (s.proj q.1).map q.2)
        ((prodEquiv X).symm_apply_apply ⟨j, i⟩)).symm))

end Products

instance : HasFiniteProducts SortTheory := by
  refine ⟨fun n => ⟨fun K => ?_⟩⟩
  have : HasLimit (Discrete.functor (fun j => K.obj ⟨j⟩)) := ⟨⟨_, isLimitProdFan _⟩⟩
  exact hasLimit_of_iso (F := Discrete.functor (fun j => K.obj ⟨j⟩))
    (Discrete.natIso (fun _ => Iso.refl _))

/-- The class of the models `(A_n)` such that some `A_n` is empty or that all the `A_n` have at most
one element. -/
def smallClass : ObjectProperty (SortTheory ⥤ Type) := fun M => IsModel M ∧
  ((∃ n, IsEmpty (M.obj (base n))) ∨ ∀ n, Subsingleton (M.obj (base n)))

theorem isModel_piFunctor {J : Type} (N : J → SortTheory ⥤ Type) (hN : ∀ j, IsModel (N j)) :
    IsModel (piFunctor N) := by
  refine isModel_of_bijective (fun n X y => ?_) (fun n X a b h => ?_)
  · choose a ha using fun j => (hN j).exists_elem (productIsProduct X) (fun i => y i j)
    exact ⟨a, fun i => funext fun j => ha j i⟩
  · exact funext fun j => (hN j).ext_elem (productIsProduct X) (fun i => congrFun (h i) j)

/-- This class is stable under products, submodels and quotients. -/
theorem smallClass_isBirkhoffClass : IsBirkhoffClass smallClass where
  isModel _ h := h.1
  pi {J} N hN := by
    refine ⟨isModel_piFunctor N (fun j => (hN j).1), ?_⟩
    by_cases h : ∃ j n, IsEmpty ((N j).obj (base n))
    · obtain ⟨j, n, h⟩ := h
      exact .inl ⟨n, ⟨fun y => h.false (y j)⟩⟩
    · refine .inr (fun n => ⟨fun y z => funext fun j => ?_⟩)
      have := ((hN j).2.resolve_left (fun ⟨n, hn⟩ => h ⟨j, n, hn⟩)) n
      exact Subsingleton.elim _ _
  sub φ hM hN hφ := by
    refine ⟨hM, hN.2.imp (fun ⟨n, h⟩ => ⟨n, ⟨fun y => h.false (φ.app _ y)⟩⟩) (fun h n => ?_)⟩
    have := h n
    exact (hφ (base n)).subsingleton
  quot φ hN hM hφ := by
    refine ⟨hN, ?_⟩
    rcases hM.2 with ⟨n, h⟩ | h
    · refine .inl ⟨n, ⟨fun y => ?_⟩⟩
      obtain ⟨z, _⟩ := hφ _ y
      exact h.false z
    · refine .inr (fun n => ⟨fun y z => ?_⟩)
      obtain ⟨y, rfl⟩ := hφ _ y
      obtain ⟨z, rfl⟩ := hφ _ z
      have := h n
      rw [Subsingleton.elim y z]

/-- The representable model `Hom(r, -)` is in the class: only finitely many sorts occur in `r`. -/
theorem smallClass_coyoneda (r : SortTheory) : smallClass (coyoneda.obj (op r)) := by
  refine ⟨⟨fun n => inferInstance⟩, .inl ?_⟩
  obtain ⟨n, hn⟩ := (Set.finite_range r.sort).exists_notMem
  exact ⟨n, ⟨fun f : r ⟶ base n => hn ⟨f.map (0 : Fin 1), f.w (0 : Fin 1)⟩⟩⟩

/-- The model all the terms of which are the set with two elements. -/
def boolModel : SortTheory ⥤ Type where
  obj r := Fin r.len → Bool
  map f := ↾fun y i => y (f.map i)

theorem isModel_boolModel : IsModel boolModel := by
  refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
  have : PreservesLimit (Discrete.functor (fun j => K.obj ⟨j⟩)) boolModel := by
    let X : Fin n → SortTheory := fun j => K.obj ⟨j⟩
    refine preservesLimit_of_preserves_limit_cone (isLimitProdFan X)
      ((isLimitMapConeFanMkEquiv boolModel X _).symm ?_)
    refine ((Types.isLimit_iff_bijective_sectionOfCone _).2 ⟨fun a b hab => ?_, fun s => ?_⟩).some
    · funext i
      obtain ⟨⟨j, i⟩, rfl⟩ := (prodEquiv X).surjective i
      exact congrFun (congrFun (congrArg Subtype.val hab) ⟨j⟩) i
    · let y (j : Fin n) : Fin (X j).len → Bool := s.val ⟨j⟩
      refine ⟨fun i => y ((prodEquiv X).symm i).1 ((prodEquiv X).symm i).2,
        Subtype.ext (funext ?_)⟩
      rintro ⟨j⟩
      funext i
      exact congrArg (fun q : Σ j, Fin (X j).len => y q.1 q.2)
        ((prodEquiv X).symm_apply_apply ⟨j, i⟩)
  exact preservesLimit_of_iso_diagram boolModel
    (Discrete.natIso (fun _ => Iso.refl _) : Discrete.functor (fun j : Fin n => K.obj ⟨j⟩) ≅ K)

/-- Birkhoff's theorem fails for infinitely many sorts without further hypothesis: the class
`smallClass` of models of the theory of the sequences of objects is stable under products, submodels
and quotients, every equation satisfied by its members is trivial, hence satisfied by
all models, but it does not contain all the models. -/
theorem birkhoff_fails_infinitely_many_sorts : IsBirkhoffClass smallClass ∧
    (∀ {r s : SortTheory} (f g : r ⟶ s), IsEquation smallClass f g → f = g) ∧
    IsModel boolModel ∧ ¬ smallClass boolModel := by
  refine ⟨smallClass_isBirkhoffClass, fun {r s} f g h => ?_, isModel_boolModel, fun h => ?_⟩
  · have := ConcreteCategory.congr_hom (h _ (smallClass_coyoneda r)) (𝟙 r)
    exact (Category.id_comp f).symm.trans (this.trans (Category.id_comp g))
  · rcases h.2 with ⟨n, h⟩ | h
    · exact h.false (fun _ : Fin 1 => true)
    · have := (h 0).elim (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      exact Bool.noConfusion (congrFun this 0)

end SortTheory

end

end LeanPool.ManySortedBirkhoff
