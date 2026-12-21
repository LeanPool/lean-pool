/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.RelativeCohomologyMayerVietoris
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The two summands in relative cohomological Mayer–Vietoris

Public module ID: M2066.

The native relative sequence is obtained by dualizing the actual
diagonal-and-difference chain sequence. This module identifies its middle
object with the two original relative cochain complexes. The comparison
retains the two specified inclusions and the difference sign; passing to
cohomology therefore gives the actual restriction maps used in gluing.

These are the additive-category adapters for the standard singular
Mayer–Vietoris argument.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open CategoryTheory Limits HomologicalComplex Opposite

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

universe u

variable (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The canonical dual-biproduct comparison for the original relative cochain sequence. -/
def relativeSingularCochainMayerVietorisMiddleIso (A B : Set X) :
    (relativeSingularCochainMayerVietorisSequence R A B).X₂ ≅
      relativeSingularCochains R A ⊞ relativeSingularCochains R B :=
  (singularCochainDualFunctor R).mapIso
      (biprod.opIso (relativeSingularChains R A) (relativeSingularChains R B)) ≪≫
    (singularCochainDualFunctor R).mapBiprod
      (op (relativeSingularChains R A)) (op (relativeSingularChains R B))

/-- The first middle projection is dual to the original first chain inclusion. -/
theorem relativeSingularCochainMayerVietorisMiddleIso_hom_fst (A B : Set X) :
    (relativeSingularCochainMayerVietorisMiddleIso R A B).hom ≫ biprod.fst =
      (singularCochainDualFunctor R).map
        (biprod.inl : relativeSingularChains R A ⟶
          relativeSingularChains R A ⊞ relativeSingularChains R B).op := by
  dsimp only [relativeSingularCochainMayerVietorisMiddleIso]
  erw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst]
  change (singularCochainDualFunctor R).map _ ≫
    (singularCochainDualFunctor R).map _ = _
  erw [← Functor.map_comp, biprod.opIso_hom_fst]
  rfl

/-- The second middle projection is dual to the original second chain inclusion. -/
theorem relativeSingularCochainMayerVietorisMiddleIso_hom_snd (A B : Set X) :
    (relativeSingularCochainMayerVietorisMiddleIso R A B).hom ≫ biprod.snd =
      (singularCochainDualFunctor R).map
        (biprod.inr : relativeSingularChains R B ⟶
          relativeSingularChains R A ⊞ relativeSingularChains R B).op := by
  dsimp only [relativeSingularCochainMayerVietorisMiddleIso]
  erw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd]
  change (singularCochainDualFunctor R).map _ ≫
    (singularCochainDualFunctor R).map _ = _
  erw [← Functor.map_comp, biprod.opIso_hom_snd]
  rfl

/-- The middle cohomology comparison uses the two original relative cohomology modules. -/
def relativeSingularCohomologyMayerVietorisMiddleIso (A B : Set X) (p : ℕ) :
    (relativeSingularCochainMayerVietorisSequence R A B).X₂.homology p ≅
      relativeSingularCohomology R A p ⊞ relativeSingularCohomology R B p :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p).mapIso
      (relativeSingularCochainMayerVietorisMiddleIso R A B) ≪≫
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p).mapBiprod
      (relativeSingularCochains R A) (relativeSingularCochains R B)

/-- The native middle-to-last cochain map becomes the sum of the actual restrictions. -/
theorem relativeSingularCochainMayerVietorisMiddleIso_hom_sum (A B : Set X) :
    (relativeSingularCochainMayerVietorisMiddleIso R A B).hom ≫
      biprod.desc
        ((singularCochainDualFunctor R).map
          ((relativeSingularChainsFunctor R X).map (homOfLE Set.inter_subset_left)).op)
        ((singularCochainDualFunctor R).map
          ((relativeSingularChainsFunctor R X).map (homOfLE Set.inter_subset_right)).op) =
      (relativeSingularCochainMayerVietorisSequence R A B).g := by
  -- Resolve the sum through its projections before dualizing the diagonal map.
  erw [biprod.desc_eq, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc,
    relativeSingularCochainMayerVietorisMiddleIso_hom_fst,
    relativeSingularCochainMayerVietorisMiddleIso_hom_snd,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
  congr 1
  apply Quiver.Hom.unop_inj
  simp [relativeSingularMayerVietorisShortComplex, biprod.lift_eq]

private theorem map_op_comp_three {C D : Type*} [Category C] [Category D]
    (H : Cᵒᵖ ⥤ D) {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : W ⟶ Z)
    (h : a ≫ b ≫ c = d) :
    H.map c.op ≫ H.map b.op ≫ H.map a.op = H.map d.op := by
  simpa only [op_comp, H.map_comp, Category.assoc] using congrArg (fun f ↦ H.map f.op) h

private theorem map_comp_biprod_lift {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C]
    (H : C ⥤ D) [H.Additive] [PreservesBinaryBiproducts H]
    {V W X Y Z : C} (f : V ⟶ W) (g : W ⟶ X) (j : X ⟶ Y ⊞ Z)
    (l : V ⟶ Y) (r : V ⟶ Z) (h : f ≫ g ≫ j = biprod.lift l (-r)) :
    H.map f ≫ H.map g ≫ (H.map j ≫ (H.mapBiprod Y Z).hom) =
      biprod.lift (H.map l) (-(H.map r)) := by
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, h,
    biprod.map_lift_mapBiprod, H.map_neg]

private theorem relativeChainComparison_left (A B : Set X) :
    (biprod.inl : relativeSingularChains R A ⟶
      (relativeSingularMayerVietorisShortComplex R A B).X₂) ≫
      (relativeSingularMayerVietorisShortComplex R A B).g ≫
      relativeUnionSingularChainsToRelative R A B =
    (relativeSingularChainsFunctor R X).map (homOfLE Set.subset_union_left) := by
  apply (cancel_epi (relativeSingularChainsProjection R A)).mp
  simp only [relativeSingularMayerVietorisShortComplex, relativeUnionSingularChainsToRelative,
    relativeSingularChainsFunctor, relativeSingularChainsMap, relativeSingularChainsProjection,
    coequalizer_as_cokernel, biprod.inl_desc_assoc, TopCat.ofHom_id]
  erw [cokernel.π_desc_assoc, cokernel.π_desc, cokernel.π_desc]
  rw [(singularChainsFunctor R).map_id (TopCat.of X), Category.id_comp]

private theorem relativeChainComparison_right (A B : Set X) :
    (biprod.inr : relativeSingularChains R B ⟶
      (relativeSingularMayerVietorisShortComplex R A B).X₂) ≫
      (relativeSingularMayerVietorisShortComplex R A B).g ≫
      relativeUnionSingularChainsToRelative R A B =
    -(relativeSingularChainsFunctor R X).map (homOfLE Set.subset_union_right) := by
  apply (cancel_epi (relativeSingularChainsProjection R B)).mp
  simp only [relativeSingularMayerVietorisShortComplex, relativeUnionSingularChainsToRelative,
    relativeSingularChainsFunctor, relativeSingularChainsMap, relativeSingularChainsProjection,
    coequalizer_as_cokernel, biprod.inr_desc_assoc, TopCat.ofHom_id, Preadditive.neg_comp,
    Preadditive.comp_neg]
  erw [cokernel.π_desc_assoc, cokernel.π_desc, cokernel.π_desc]
  rw [(singularChainsFunctor R).map_id (TopCat.of X), Category.id_comp]

private theorem comp_comp_projection {C : Type*} [Category C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : D ⟶ F)
    (h : c ≫ d = e) : (a ≫ b ≫ c) ≫ d = a ≫ b ≫ e := by
  simp only [Category.assoc, h]

/-- After the specified union comparison, the first map is the difference of restrictions. -/
theorem relativeSingularCochainMayerVietorisMiddleIso_comparison_difference (A B : Set X) :
    (singularCochainDualFunctor R).map (relativeUnionSingularChainsToRelative R A B).op ≫
      (relativeSingularCochainMayerVietorisSequence R A B).f ≫
      (relativeSingularCochainMayerVietorisMiddleIso R A B).hom =
    biprod.lift
      ((singularCochainDualFunctor R).map
        ((relativeSingularChainsFunctor R X).map (homOfLE Set.subset_union_left)).op)
      (-((singularCochainDualFunctor R).map
        ((relativeSingularChainsFunctor R X).map (homOfLE Set.subset_union_right)).op)) := by
  let S := relativeSingularMayerVietorisShortComplex R A B
  let D := singularCochainDualFunctor R
  let q := relativeUnionSingularChainsToRelative R A B
  have hleft := relativeChainComparison_left R A B
  have hright := relativeChainComparison_right R A B
  -- Dualize the two quotient identities separately, retaining the original minus sign.
  apply biprod.hom_ext
  · exact (comp_comp_projection (D.map q.op) (D.map S.g.op) _ _ _
      (relativeSingularCochainMayerVietorisMiddleIso_hom_fst R A B)).trans
      ((map_op_comp_three D biprod.inl S.g q _ hleft).trans (biprod.lift_fst _ _).symm)
  · have h := (map_op_comp_three D biprod.inr S.g q _ hright).trans
      (by rw [op_neg, D.map_neg])
    exact (comp_comp_projection (D.map q.op) (D.map S.g.op) _ _ _
      (relativeSingularCochainMayerVietorisMiddleIso_hom_snd R A B)).trans
      (h.trans (biprod.lift_snd _ _).symm)

/-- In cohomology the middle-to-last map is the sum of the original relative restrictions. -/
theorem relativeSingularCohomologyMayerVietorisMiddleIso_hom_sum (A B : Set X) (p : ℕ) :
    (relativeSingularCohomologyMayerVietorisMiddleIso R A B p).hom ≫
      biprod.desc
        (relativeSingularCohomologyRestriction R (A ∩ B) A Set.inter_subset_left p)
        (relativeSingularCohomologyRestriction R (A ∩ B) B Set.inter_subset_right p) =
      homologyMap (relativeSingularCochainMayerVietorisSequence R A B).g p := by
  let H := homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p
  dsimp only [relativeSingularCohomologyMayerVietorisMiddleIso]
  change (H.map (relativeSingularCochainMayerVietorisMiddleIso R A B).hom ≫
    (H.mapBiprod (relativeSingularCochains R A) (relativeSingularCochains R B)).hom) ≫
    biprod.desc (H.map _) (H.map _) = H.map _
  erw [Category.assoc, biprod.mapBiprod_hom_desc, ← H.map_comp]
  exact congrArg H.map (relativeSingularCochainMayerVietorisMiddleIso_hom_sum R A B)

/-- In cohomology the union comparison identifies the first map with the actual difference. -/
theorem relativeSingularCohomologyMayerVietorisMiddleIso_comparison_difference
    (A B : Set X) (p : ℕ) :
    relativeUnionCohomologyComparison R A B p ≫
      homologyMap (relativeSingularCochainMayerVietorisSequence R A B).f p ≫
      (relativeSingularCohomologyMayerVietorisMiddleIso R A B p).hom =
    biprod.lift
      (relativeSingularCohomologyRestriction R A (A ∪ B) Set.subset_union_left p)
      (-(relativeSingularCohomologyRestriction R B (A ∪ B) Set.subset_union_right p)) := by
  let H := homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p
  change H.map _ ≫ H.map _ ≫
    (H.map (relativeSingularCochainMayerVietorisMiddleIso R A B).hom ≫
      (H.mapBiprod (relativeSingularCochains R A) (relativeSingularCochains R B)).hom) =
    biprod.lift (H.map _) (-(H.map _))
  exact map_comp_biprod_lift H
    ((singularCochainDualFunctor R).map (relativeUnionSingularChainsToRelative R A B).op)
    (relativeSingularCochainMayerVietorisSequence R A B).f
    (relativeSingularCochainMayerVietorisMiddleIso R A B).hom _ _
    (relativeSingularCochainMayerVietorisMiddleIso_comparison_difference R A B)

end AtiyahSinger
