/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.AugmentedComplex.Subcomplex

/-!
The homology of a direct sum and the exact sequence for sums of subcomplexes.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open Function LinearMap _root_.ExoticFourSphere.AlgebraicTopology.AugmentedComplex.Subcomplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable (A : AugmentedComplex.{u, v} k) (B : AugmentedComplex.{u, w} k) {C
  : AugmentedComplex.{u, w'} k}
variable {n : ℕ}
/-- The direct sum of two augmented complexes with coordinatewise differentials. -/
def directSum : AugmentedComplex.{u, max v w} k where
  M := fun n => A.M n × B.M n
  d := LinearMap.prodMap A.d B.d
  sq x := Prod.ext (A.sq x.1) (B.sq x.2)
namespace directSum
/-- Include the first summand in the direct sum of augmented complexes. -/
def i₁ : A.Hom (A.directSum B) := ⟨inl k _ _, fun _ => Prod.ext rfl (map_zero B.d)⟩
/-- Include the second summand in the direct sum of augmented complexes. -/
def i₂ : B.Hom (A.directSum B) := ⟨inr k _ _, fun _ => Prod.ext (map_zero A.d) rfl⟩
/-- Project the direct sum of augmented complexes onto its first summand. -/
def π₁ : (A.directSum B).Hom A := ⟨fst k _ _, fun _ => rfl⟩
/-- Project the direct sum of augmented complexes onto its second summand. -/
def π₂ : (A.directSum B).Hom B := ⟨snd k _ _, fun _ => rfl⟩
variable {A B}
/-- Pair two morphisms with the same source as a morphism into the direct sum. -/
def mk (f : Hom C A) (g : Hom C B) : Hom C (A.directSum B) :=
  ⟨f.f.prod g.f, fun x => Prod.ext (f.comm x) (g.comm x)⟩
/-- The elim is `((π₁ _ _).compose f).add ((π₂ _ _).compose g)`. -/
def elim (f : A.Hom C) (g : B.Hom C) : Hom (A.directSum B) C :=
  ((π₁ _ _).compose f).add ((π₂ _ _).compose g)
-- biproduct identities imply same on homology
variable (A B)
lemma sum_projections_eq_id : ((π₁ A B).compose (i₁ A B)).add ((π₂ A B).compose (i₂ A B)) =.id
    (A.directSum B) := by
  apply Hom.ext; intro m x; exact Prod.ext (add_zero x.1) (zero_add x.2)
lemma fst_inl : (i₁ A B).compose (π₁ A B) =.id A := Hom.ext _ _ fun _ _ => rfl
lemma snd_inr : (i₂ A B).compose (π₂ A B) =.id B := Hom.ext _ _ fun _ _ => rfl
lemma snd_inl : (i₁ A B).compose (π₂ A B) = .zero := Hom.ext _ _ fun _ _ => rfl
lemma fst_inr : (i₂ A B).compose (π₁ A B) = .zero := Hom.ext _ _ fun _ _ => rfl

/-- The homology linear equivalence `(A.directSum B).H n ≃ₗ[k] A.H n × B.H n`. -/
def homologyEquiv (n) : (A.directSum B).H n ≃ₗ[k] A.H n × B.H n :=
 LinearEquiv.ofLinearMap (((π₁ A B).homologyMap n).prod ((π₂ A B).homologyMap n)) (((i₁ A
   B).homologyMap n).coprod ((i₂ A B).homologyMap n)) (by
   apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
   · change (π₁ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = x
     rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Hom.homologyMap_comp,
       ← Hom.homologyMap_comp, fst_inl, fst_inr, Hom.homologyMap_zero, Hom.homologyMap_id]
     exact add_zero _
   · change (π₂ A B).homologyMap n ((i₁ A B).homologyMap n x + (i₂ A B).homologyMap n y) = y
     rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Hom.homologyMap_comp,
       ← Hom.homologyMap_comp, snd_inl, snd_inr, Hom.homologyMap_zero, Hom.homologyMap_id]
     exact zero_add _)
 (LinearMap.ext fun x => DFunLike.congr_fun (x:=x) (show (i₁ A B).homologyMap n ∘ₗ (π₁ A
   B).homologyMap n + (i₂ A B).homologyMap n ∘ₗ (π₂ A B).homologyMap n = LinearMap.id from by
   rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,← Hom.homologyMap_add,
     sum_projections_eq_id, Hom.homologyMap_id]))
end directSum
namespace Subcomplex
variable {A B} (T L : Subcomplex A)
-- `T ⊓ L → T⊕L → T+L`
/-- Include the intersection into each summand of the direct sum of two subcomplexes. -/
def diagonal : Hom (T.inter L).complex (T.complex.directSum L.complex) :=
    directSum.mk (inclusionMap (T.inter_le_left L)) (inclusionMap (T.inter_le_right L))
/-- Map the direct sum to the sum subcomplex by subtracting the right inclusion. -/
def fromUnion : Hom (T.complex.directSum L.complex) (T.plus L).complex :=
    directSum.elim (inclusionMap (T.left_le_sum L)) (Hom.zero.sub (inclusionMap (T.right_le_sum L)))
lemma fromUnionVal (x : (T.complex.directSum L.complex).M n) : (T.plus L).inclusion.f
    ((T.fromUnion L).f x) =
    T.inclusion.f ((directSum.π₁ _ _).f x)-L.inclusion.f ((directSum.π₂ _ _).f x)
      := by change (x.1).val+(0 - x.2.val) = x.1.val -x.2.val; abel

lemma unionSeq : ShortExact (T.diagonal L) (T.fromUnion L) := by
  refine ⟨fun n x y h => Subtype.ext ?_, fun n y => ?_, fun n x => ?_⟩
  · exact congrArg (fun x : (T.complex.directSum L.complex).M _ => x.1.val) h
  · obtain ⟨x, hx, z, hz, e⟩ := (T.mem_plus L).1 y.property
    refine ⟨(⟨x, hx⟩, ⟨-z, L.S.neg_mem hz⟩), Subtype.ext ?_⟩
    refine (T.fromUnionVal L _).trans ?_; change x - -z = y.val; rwa [sub_neg_eq_add]
  constructor
  · intro h
    have W : x.1.val = x.2.val := sub_eq_zero.mp ((T.fromUnionVal L _).symm.trans (by rw [h,
        map_zero]))
    have a : x.1.val∈L.S := W.symm ▸ x.2.property
    exact ⟨(T.inter L).term x.1.val ⟨x.1.property, a⟩, Prod.ext rfl (Subtype.ext W)⟩
  rintro ⟨y, rfl⟩; apply (T.plus L).shortExact.inj n; rw [fromUnionVal,
    map_zero]; exact sub_self y.val
end Subcomplex
end AlgebraicTopology.AugmentedComplex

end

end

end ExoticFourSphere
