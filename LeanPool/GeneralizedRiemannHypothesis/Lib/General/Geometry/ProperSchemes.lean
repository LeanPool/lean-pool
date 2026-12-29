/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.ConstantFunctions
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProperBaseChange.ProperBaseChange

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `exists_finiteType_atlas` adapts `AlgebraicGeometry.compactSpace_iff_exists` from
-- `Mathlib/AlgebraicGeometry/Morphisms/QuasiCompact.lean`.

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A proper scheme has closed diagonal and valuative lifting from one affine atlas. -/

@[expose] public section

namespace GRH

open CategoryTheory Limits AlgebraicGeometry CommRingCat Scheme Spec terminal Ideal TopologicalSpace
  PrimeSpectrum Set Cofan.IsColimit IsOpenImmersion Fintype prod
variable {X R} (s : X ⟶ Spec R)

/-- For X proper over Spec R there is a morphism a: Spec T → X, locally of finite type, through
which every morphism Spec O → X factors, for all rings O satisfying `IsComparableRing`. -/
lemma exists_finiteType_atlas [IsProper s] : ∃ T a, @LocallyOfFiniteType _ X a ∧ ∀ O,
    IsComparableRing (@id (carrier O)) → ∀ z, ∃ u, @map T O u ≫ a = z :=
  let U := X.affineCover.finiteSubcover (H := QuasiCompact.compactSpace_of_compactSpace s)
  ⟨_, inv (toSpecΓ _) ≫ Sigma.desc U.f, locallyOfFiniteType_comp (hg :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc inferInstance) .., fun O h z ↦ by
  choose m M l using fun x : Spec O ↦ exists_le_maximal _ x.isPrime.ne_top'
  choose g n k using (exists_range_iff.1 <| isTopologicalBasis_basic_opens.isOpen_iff.1
    (z ⁻¹ᵁ Hom.opensRange _).is_open' ⟨_, M · |>.isPrime⟩ (U.covers _))
  choose e n h d using (exists_idempotent_dvd_of_notMem h (M _) <| n ·)
  let C x : Clopens (Spec O) := isIdempotentElemEquivClopens ⟨_, h x⟩
  have ⟨t, _⟩ := finite_cover_nhds (C · |>.isOpen.mem_nhds (by tauto))
  choose g l _ D using exists_disjointed_le (t.restrict C)
  have ⟨c⟩ := nonempty_isColimit_cofanMk_of (Opens.ι <| g · |>.toOpens)
    (by simp_all [Clopens.ext_iff, iUnion_subtype]) (D.mono (by simp [← Opens.coe_disjoint]))
  use preimage (desc c (fun x ↦ lift _ (Opens.ι _ ≫ z) (range_subset_iff.2 (k _ <| l x ·.property ∘
    mem_of_dvd _ (d x))) ≫ Sigma.ι ..) ≫ toSpecΓ _), hom_ext c _ _ (by simp [-cofan_mk_inj]; simp)⟩

/-- If s: X → Spec R is a proper morphism of schemes, then the functor of points of X over R is
proper in the sense of `IsProperOver`. -/
lemma isProperOver_pointsToBase [IsProper s] :
  IsProperOver (pointsToBase s) := have := X.isSeparated_iff.2 (comp_from s ▸ {})
  ⟨fun C ⟨x⟩ ⟨y⟩ ↦
    (exists_ideal_le_ker_iff_factors (diag X) (prod.lift x y)).imp (by
      rintro I ⟨_, factors⟩ O f
      rw [factors]
      symm
      change (∃ z, z ≫ diag X = Spec.map f ≫ prod.lift x y) ↔
        ULift.up (Spec.map f ≫ x) = ULift.up (Spec.map f ≫ y)
      rw [ULift.up_inj]
      constructor
      · rintro ⟨z, hz⟩
        have firstProjection := congrArg (· ≫ prod.fst) hz
        have secondProjection := congrArg (· ≫ prod.snd) hz
        simp only [Category.assoc, prod.lift_fst, prod.lift_snd, diag,
          Category.comp_id] at firstProjection secondProjection
        exact firstProjection.symm.trans secondProjection
      · intro h
        refine ⟨Spec.map f ≫ x, prod.hom_ext ?_ ?_⟩
        · simp [diag]
        · simpa [diag] using h),
    (exists_finiteType_atlas s).imp fun _ ⟨a, _, H⟩ ↦
    ⟨⟨a⟩, fun O z h ↦ ((IsProper.eq_valuativeCriterion.le _ _ s ‹_›).1.1.1 ⟨O, _, z.down,
    map (ofHom (.codRestrict _ _ h)), ⟨homEquiv.injective (by aesop)⟩⟩).elim fun ⟨⟨l⟩, _⟩ ↦
    (H _ isTest_of_preValuationRing.isComparableRing l.l).imp (by
      intros
      simp_all only [Functor.comp_obj, Functor.rightOp_obj, Spec_obj, uliftYoneda_obj_obj,
        Functor.comp_map, Functor.rightOp_map, op_comp, Spec_map, unop_comp, Quiver.Hom.unop_op,
        map_comp, uliftYoneda_obj_map, Category.assoc, TypeCat.ofHom_apply]
      congrm ⟨$(l.fac_left)⟩)⟩⟩

end GRH
