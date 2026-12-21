/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# A disjoint cover by subobjects is a coproduct

In a finitary extensive category, a finite family of subobjects `S i` of `X` that are pairwise
disjoint (`S i ⊓ S j = ⊥` for `i ≠ j`) gives a monomorphism `∐ S i ⟶ X`. If moreover their joint
image is all of `X`, this morphism is an epimorphism, hence an isomorphism in a balanced category.
A topos of sheaves of sets is such a category.

## Main results

* `LeanPool.ToposTheoreticBridges.DisjointCover.hom_ext_of_sigma`: in a finitary pre-extensive
  category, two morphisms out of `Z` agree when they agree on the pullbacks of the coprojections
  of a finite coproduct along a morphism `Z ⟶ ∐ Y`;
* `LeanPool.ToposTheoreticBridges.DisjointCover.mono_sigmaDesc`: pairwise disjoint subobjects
  give a monomorphism out of their coproduct;
* `LeanPool.ToposTheoreticBridges.DisjointCover.isIso_sigmaDesc`: pairwise disjoint subobjects
  with joint image `⊤` present their ambient object as their coproduct.

## Implementation notes

The monomorphism is checked on generalised elements `a b : Z ⟶ ∐ S i`. Pulling the coproduct back
along `a`, then along `b`, cuts `Z` into pieces on which `a` lands in one `S i` and `b` in one
`S j`. For `i = j` the two agree since `S i ⟶ X` is mono. For `i ≠ j` the piece maps to
`S i ⊓ S j = ⊥`, which is initial, and initial objects are strict in an extensive category.
-/

@[expose] public section

namespace LeanPool.ToposTheoreticBridges

namespace DisjointCover

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- Two morphisms out of `Z` agree when they agree on the pullbacks of the coprojections of a
finite coproduct along a morphism `Z ⟶ ∐ Y`. -/
theorem hom_ext_of_sigma [FinitaryPreExtensive C] [HasPullbacks C] {ι : Type} [Finite ι]
    {Y : ι → C} {Z W : C} (f : Z ⟶ ∐ Y) {g h : Z ⟶ W}
    (H : ∀ i, pullback.fst f (Sigma.ι Y i) ≫ g = pullback.fst f (Sigma.ι Y i) ≫ h) :
    g = h := by
  have hπ : IsIso (Sigma.desc (Sigma.ι Y)) := by
    convert (inferInstance : IsIso (𝟙 (∐ Y)))
    ext i
    simp
  have := FinitaryPreExtensive.isIso_sigmaDesc_fst (Sigma.ι Y) f hπ
  rw [← cancel_epi (Sigma.desc fun i => pullback.fst f (Sigma.ι Y i))]
  ext i
  simpa using H i

/-- Pairwise disjoint subobjects give a monomorphism out of their coproduct. -/
theorem mono_sigmaDesc [FinitaryExtensive C] [HasPullbacks C] {ι : Type} [Finite ι] {X : C}
    (S : ι → Subobject X) (hdisj : Pairwise fun i j => S i ⊓ S j = ⊥) :
    Mono (Sigma.desc fun i => (S i).arrow) := by
  refine ⟨fun {Z} a b hab => hom_ext_of_sigma a fun i => ?_⟩
  refine hom_ext_of_sigma (pullback.fst a (Sigma.ι (fun k => (S k : C)) i) ≫ b) fun j => ?_
  have ha := pullback.condition (f := a) (g := Sigma.ι (fun k => (S k : C)) i)
  have hb := pullback.condition
    (f := pullback.fst a (Sigma.ι (fun k => (S k : C)) i) ≫ b)
    (g := Sigma.ι (fun k => (S k : C)) j)
  have key : (pullback.fst (pullback.fst a (Sigma.ι (fun k => (S k : C)) i) ≫ b)
        (Sigma.ι (fun k => (S k : C)) j) ≫ pullback.snd a (Sigma.ι (fun k => (S k : C)) i)) ≫
        (S i).arrow =
      pullback.snd (pullback.fst a (Sigma.ι (fun k => (S k : C)) i) ≫ b)
        (Sigma.ι (fun k => (S k : C)) j) ≫ (S j).arrow := by
    have e1 := congrArg (fun t => t ≫ Sigma.desc fun k => (S k).arrow) ha
    have e2 := congrArg (fun t => t ≫ Sigma.desc fun k => (S k).arrow) hb
    simp only [Category.assoc, Sigma.ι_comp_desc] at e1 e2
    rw [Category.assoc, ← e1, hab, e2]
  by_cases hij : i = j
  · subst hij
    have hc := (cancel_mono (S i).arrow).1 key
    rw [ha, ← Category.assoc, hc, ← hb]
  · let t := (Subobject.inf_isPullback (S i) (S j)).lift _ _ key ≫
      Subobject.ofLE _ _ (le_of_eq (hdisj hij)) ≫ (Subobject.botCoeIsoInitial).hom
    rw [← cancel_epi (inv t)]
    exact initial.hom_ext _ _

/-- Pairwise disjoint subobjects whose joint image is `⊤` present their ambient object as their
coproduct. -/
theorem isIso_sigmaDesc [FinitaryExtensive C] [HasPullbacks C] [HasImages C] [HasEqualizers C]
    [Balanced C] {ι : Type} [Finite ι] {X : C} (S : ι → Subobject X)
    (hdisj : Pairwise fun i j => S i ⊓ S j = ⊥)
    (htop : imageSubobject (Sigma.desc fun i => (S i).arrow) = ⊤) :
    IsIso (Sigma.desc fun i => (S i).arrow) := by
  have := mono_sigmaDesc S hdisj
  have : IsIso (imageSubobject (Sigma.desc fun i => (S i).arrow)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 htop
  have : Epi (Sigma.desc fun i => (S i).arrow) := by
    rw [← imageSubobject_arrow_comp (Sigma.desc fun i => (S i).arrow)]
    infer_instance
  exact isIso_of_mono_of_epi _

end DisjointCover

end LeanPool.ToposTheoreticBridges
