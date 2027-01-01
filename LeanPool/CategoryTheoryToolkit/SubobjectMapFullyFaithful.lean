/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Faithfulness and fullness from maps on subobjects

Let `F : C ⥤ D` preserve monomorphisms, inducing for every `X` a map
`F_* : Subobject X → Subobject (F X)`, `[m] ↦ [F m]` (`Functor.subobjectMap`). Suppose `C`
has equalizers that `F` preserves. If every `F_*` is injective, then `F` is faithful and reflects
isomorphisms. If `C` also has binary products that `F` preserves and every `F_*` is bijective,
then `F` is full, hence fully faithful.

Faithfulness goes through equalizers: if `F f = F g`, the equalizer of `f` and `g` is sent to an
isomorphism, so it is the top subobject. Conservativity follows because a faithful functor
reflects monomorphisms. Fullness goes through graphs: the graph of `h : F X ⟶ F Y` is a
subobject of `F (X ⨯ Y) ≅ F X ⨯ F Y`, hence the image of a subobject `Γ ⊆ X ⨯ Y` whose first
projection is invertible, and `h` is the image of `Γ → Y` composed with the inverse of `Γ → X`.

The full-faithfulness result generalizes direction ⇐ of Grothendieck's criterion for exact
functors between multigaloisian categories: `u` is fully faithful if and only if, for every
object `X`, `Y ↦ u(Y)` is a bijection from the subobjects of `X` onto those of `u(X)`.

Lemma 2.3 of Alderliefste, hexagon:2612.04464v2 (https://hexagonmath.org/2612.04464v2), an
AI-produced note not checked by a person, states the criterion for left exact functors. This file
adapts the [GrothendieckArchivesProofs formalization][source], which also gives the
injectivity-only criteria for faithfulness and reflection of isomorphisms.

[source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/cb28e183b061430a27282ddb48bf91109ff164c1/Grothendieck/CategoryTheory/SubobjectFullyFaithful.lean

## Main statements

* `CategoryTheory.Functor.subobjectMap`: the map `F_*` on subobjects, for `F` preserving
  monomorphisms.
* `CategoryTheory.Functor.faithful_of_injective_subobjectMap`: `F_*` injective for all `X`
  implies `F` faithful.
* `CategoryTheory.Functor.reflectsIsomorphisms_of_injective_subobjectMap`: `F_*` injective for
  all `X` implies that `F` reflects isomorphisms.
* `CategoryTheory.Functor.full_of_bijective_subobjectMap`,
  `CategoryTheory.Functor.fullyFaithfulOfBijectiveSubobjectMap`: `F_*` bijective for all `X`
  implies `F` full, hence fully faithful.
* `CategoryTheory.Functor.bijective_subobjectMap_of_comp`: if `(F ⋙ G)_*` is bijective at `X`
  and `G_*` is injective at `F X`, then `F_*` is bijective at `X`.

## References

* A. Grothendieck, *Groupe fondamental*, Montpellier archives, cote 29, p. 216.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The map `Subobject X → Subobject (F.obj X)`, `[m] ↦ [F.map m]`, induced by a functor
preserving monomorphisms. -/
noncomputable def subobjectMap (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C) :
    Subobject X → Subobject (F.obj X) :=
  Subobject.lift (fun _ f _ => Subobject.mk (F.map f)) (fun _ _ f g _ _ i w =>
    Subobject.mk_eq_mk_of_comm _ _ (F.mapIso i) (by rw [Functor.mapIso_hom, ← F.map_comp, w]))

@[simp]
theorem subobjectMap_mk (F : C ⥤ D) [F.PreservesMonomorphisms] {X A : C} (f : A ⟶ X) [Mono f] :
    F.subobjectMap X (Subobject.mk f) = Subobject.mk (F.map f) :=
  rfl

@[simp]
theorem subobjectMap_top (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C) :
    F.subobjectMap X ⊤ = ⊤ := by
  rw [Subobject.top_eq_id, subobjectMap_mk]
  exact Subobject.mk_eq_top_of_isIso _

/-- If `F_*` is injective at `X`, a monomorphism `m` into `X` with `F.map m` an isomorphism is an
isomorphism. -/
theorem isIso_of_injective_subobjectMap (F : C ⥤ D) [F.PreservesMonomorphisms] {X A : C}
    (hF : Function.Injective (F.subobjectMap X)) (m : A ⟶ X) [Mono m] [IsIso (F.map m)] :
    IsIso m := by
  rw [Subobject.isIso_iff_mk_eq_top]
  apply hF
  rw [subobjectMap_mk, subobjectMap_top, Subobject.mk_eq_top_of_isIso]

/-- The map induced on subobjects by a composite is the composite of the induced maps. -/
theorem subobjectMap_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C) :
    (F ⋙ G).subobjectMap X = G.subobjectMap (F.obj X) ∘ F.subobjectMap X := by
  funext P
  induction P using Subobject.ind with
  | h f => rfl

/-- If `(F ⋙ G)_*` is bijective at `X` and `G_*` is injective at `F X`, then `F_*` is bijective
at `X`. -/
theorem bijective_subobjectMap_of_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C)
    (hFG : Function.Bijective ((F ⋙ G).subobjectMap X))
    (hG : Function.Injective (G.subobjectMap (F.obj X))) :
    Function.Bijective (F.subobjectMap X) := by
  rw [subobjectMap_comp] at hFG
  exact ⟨hFG.injective.of_comp, hFG.surjective.of_comp_left hG⟩

section Equalizers

variable [HasEqualizers C] (F : C ⥤ D) [F.PreservesMonomorphisms]
  [PreservesLimitsOfShape WalkingParallelPair F]

/-- A functor preserving monomorphisms and equalizers which is injective on the subobjects of
every object is faithful. -/
theorem faithful_of_injective_subobjectMap
    (hF : ∀ X, Function.Injective (F.subobjectMap X)) : F.Faithful where
  map_injective {X Y} f g hfg := by
    have : IsIso (F.map (equalizer.ι f g)) :=
      isIso_limit_cone_parallelPair_of_eq hfg (isLimitOfHasEqualizerOfPreservesLimit F f g)
    have := isIso_of_injective_subobjectMap F (hF X) (equalizer.ι f g)
    rw [← cancel_epi (equalizer.ι f g)]
    exact equalizer.condition f g

/-- A functor preserving monomorphisms and equalizers which is injective on the subobjects of
every object reflects isomorphisms. -/
theorem reflectsIsomorphisms_of_injective_subobjectMap
    (hF : ∀ X, Function.Injective (F.subobjectMap X)) : F.ReflectsIsomorphisms where
  reflects {Γ X} p _ := by
    have := faithful_of_injective_subobjectMap F hF
    have : Mono p := F.mono_of_mono_map inferInstance
    exact isIso_of_injective_subobjectMap F (hF X) p

variable [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) F]

/-- A functor preserving monomorphisms, equalizers and binary products which is bijective on the
subobjects of every object is full. -/
theorem full_of_bijective_subobjectMap
    (hF : ∀ X, Function.Bijective (F.subobjectMap X)) : F.Full where
  map_surjective {X Y} h := by
    have := reflectsIsomorphisms_of_injective_subobjectMap F (fun X => (hF X).injective)
    let l := isLimitOfHasBinaryProductOfPreservesLimit F X Y
    let γ' := BinaryFan.IsLimit.lift' l (𝟙 (F.obj X)) h
    let γ : F.obj X ⟶ F.obj (X ⨯ Y) := γ'.val
    have hγ₁ : γ ≫ F.map prod.fst = 𝟙 _ := γ'.prop.left
    have hγ₂ : γ ≫ F.map prod.snd = h := γ'.prop.right
    have : IsSplitMono γ := ⟨⟨⟨F.map prod.fst, hγ₁⟩⟩⟩
    obtain ⟨P, hP⟩ := (hF (X ⨯ Y)).surjective (Subobject.mk γ)
    rw [← Subobject.mk_arrow P, subobjectMap_mk] at hP
    let θ := Subobject.isoOfMkEqMk _ _ hP
    have hθ : θ.hom ≫ γ = F.map P.arrow := by
      rw [Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]
    have h₁ : F.map (P.arrow ≫ prod.fst) = θ.hom := by
      rw [F.map_comp, ← hθ, Category.assoc, hγ₁, Category.comp_id]
    have : IsIso (F.map (P.arrow ≫ prod.fst)) := by rw [h₁]; infer_instance
    have : IsIso (P.arrow ≫ prod.fst) := isIso_of_reflects_iso _ F
    refine ⟨CategoryTheory.inv (P.arrow ≫ prod.fst) ≫ P.arrow ≫ prod.snd, ?_⟩
    rw [F.map_comp, F.map_inv, F.map_comp P.arrow prod.snd, ← hθ, Category.assoc, hγ₂,
      IsIso.inv_comp_eq, h₁]

/-- A functor preserving monomorphisms, equalizers and binary products which is bijective on the
subobjects of every object is fully faithful. -/
noncomputable def fullyFaithfulOfBijectiveSubobjectMap
    (hF : ∀ X, Function.Bijective (F.subobjectMap X)) : F.FullyFaithful :=
  have := faithful_of_injective_subobjectMap F (fun X => (hF X).injective)
  have := full_of_bijective_subobjectMap F hF
  Functor.FullyFaithful.ofFullyFaithful F

end Equalizers

end CategoryTheory.Functor
