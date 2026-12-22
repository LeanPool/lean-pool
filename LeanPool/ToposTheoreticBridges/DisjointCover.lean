/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Subobject.Limits

import Mathlib.CategoryTheory.Limits.EpiMono

/-!
# A disjoint cover by subobjects is a coproduct

In a finitary extensive category with pullbacks, a finite family of subobjects `S i` of `X` that
are pairwise disjoint (`S i ⊓ S j = ⊥` for `i ≠ j`) gives a monomorphism `∐ S i ⟶ X`.
If this map has an image and that image is `⊤` as a subobject of `X`, the map is an isomorphism.
A topos of sheaves of sets is such a category.

## Main results

* `LeanPool.ToposTheoreticBridges.DisjointCover.hom_ext_of_sigma` specializes Mathlib's
  `FinitaryPreExtensive.isIso_sigmaDesc_fst`. In a finitary pre-extensive category, two morphisms
  out of `Z` agree when they agree on the pullbacks of the coprojections of a finite coproduct
  along a morphism `Z ⟶ ∐ Y`.
* `LeanPool.ToposTheoreticBridges.DisjointCover.mono_sigmaDesc` gives a monomorphism from the
  coproduct of finitely many pairwise disjoint subobjects in a finitary extensive category
  with pullbacks.
* `LeanPool.ToposTheoreticBridges.DisjointCover.isIso_sigmaDesc` gives an isomorphism from the
  coproduct of finitely many pairwise disjoint subobjects in a finitary extensive category
  with pullbacks when the map has image `⊤`.

## Implementation notes

Mathlib's `FinitaryPreExtensive.isPullback_sigmaDesc` expresses the pullback of the coproduct map
along itself as a coproduct of pullbacks of the subobject arrows. The two projections agree on
the diagonal since `S i ⟶ X` is mono. For `i ≠ j` the summand maps to `S i ⊓ S j = ⊥`, which is
initial, and initial objects are strict in an extensive category.
-/

@[expose] public section

namespace LeanPool.ToposTheoreticBridges

namespace DisjointCover

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- In a finitary pre-extensive category, two morphisms out of `Z` agree when they agree on the
pullbacks of the coprojections of a finite coproduct along a morphism `Z ⟶ ∐ Y`. This follows from
Mathlib's `FinitaryPreExtensive.isIso_sigmaDesc_fst`. -/
theorem hom_ext_of_sigma [FinitaryPreExtensive C] {ι : Type} [Finite ι]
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

/-- In a finitary extensive category with pullbacks, the canonical map from the coproduct of
finitely many pairwise disjoint subobjects is a monomorphism. -/
theorem mono_sigmaDesc [FinitaryExtensive C] [HasPullbacks C] {ι : Type} [Finite ι] {X : C}
    (S : ι → Subobject X) (hdisj : Pairwise fun i j => S i ⊓ S j = ⊥) :
    Mono (Sigma.desc fun i => (S i).arrow) := by
  have square := FinitaryPreExtensive.isPullback_sigmaDesc
    (fun i => (S i).arrow) (fun i => (S i).arrow)
  apply (mono_iff_fst_eq_snd square.isLimit).2
  simp only [IsPullback.cone_fst, IsPullback.cone_snd]
  apply Sigma.hom_ext
  rintro ⟨i, j⟩
  simp only [Sigma.ι_comp_desc]
  by_cases hij : i = j
  · subst j
    rw [fst_eq_snd_of_mono_eq]
  · let t := (Subobject.inf_isPullback (S i) (S j)).lift _ _ pullback.condition ≫
      Subobject.ofLE _ _ (le_of_eq (hdisj hij)) ≫ (Subobject.botCoeIsoInitial).hom
    rw [← cancel_epi (inv t)]
    exact initial.hom_ext _ _

/-- In a finitary extensive category with pullbacks, the canonical map from the coproduct of
finitely many pairwise disjoint subobjects is an isomorphism if it has an image and that image
is `⊤` in the subobject lattice of the ambient object. -/
theorem isIso_sigmaDesc [FinitaryExtensive C] [HasPullbacks C]
    {ι : Type} [Finite ι] {X : C} (S : ι → Subobject X)
    [HasImage (Sigma.desc fun i => (S i).arrow)]
    (hdisj : Pairwise fun i j => S i ⊓ S j = ⊥)
    (htop : imageSubobject (Sigma.desc fun i => (S i).arrow) = ⊤) :
    IsIso (Sigma.desc fun i => (S i).arrow) := by
  have := mono_sigmaDesc S hdisj
  apply (Subobject.isIso_iff_mk_eq_top _).2
  simpa only [imageSubobject_mono] using htop

end DisjointCover

end LeanPool.ToposTheoreticBridges
