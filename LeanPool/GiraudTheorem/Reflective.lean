/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GiraudTheorem.Presheaf
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Left exact reflective subcategories of categories of presheaves

## Main results

* `isUniversalColimit_of_reflective`: universality of colimits passes to a reflective full
  subcategory with left exact reflection.
* `giraudAxioms_of_reflective`: a reflective full subcategory of a category of presheaves of sets
  on a small category satisfies Giraud's axioms if the reflection is left exact.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace LeanPool.GiraudTheorem

variable {D : Type*} [Category.{v} D] {T : Type u} [Category.{v} T]

/-- In a reflective full subcategory with left exact reflection, the colimits are universal if the
colimits of the same diagram in the ambient category are so. -/
lemma isUniversalColimit_of_reflective [HasFiniteLimits D] {L : D ⥤ T} {N : T ⥤ D} (adj : L ⊣ N)
    [N.Full] [N.Faithful] [PreservesFiniteLimits L] {K : Type*} [Category* K]
    [HasColimitsOfShape K D] {F : K ⥤ T} {c : Cocone F}
    (hu : ∀ d : Cocone (F ⋙ N), IsColimit d → IsUniversalColimit d) (hc : IsColimit c) :
    IsUniversalColimit c := by
  have h1 : IsUniversalColimit (L.mapCocone (colimit.cocone (F ⋙ N))) :=
    (hu _ (colimit.isColimit _)).map_reflective adj
  let e : F ≅ (F ⋙ N) ⋙ L :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫
      (Functor.associator _ _ _).symm
  have h2 := h1.precompose_isIso e.hom
  exact h2.of_iso (h2.isColimit.uniqueUpToIso hc)

/-- A reflective full subcategory of a category of presheaves of sets on a small category, with left
exact reflection, satisfies Giraud's axioms. -/
theorem giraudAxioms_of_reflective {C : Type v} [SmallCategory C] {L : (Cᵒᵖ ⥤ Type v) ⥤ T}
    {N : T ⥤ Cᵒᵖ ⥤ Type v} (adj : L ⊣ N) [N.Full] [N.Faithful] [PreservesFiniteLimits L] :
    GiraudAxioms T := by
  let r : Reflective N := { L := L, adj := adj }
  have h0 : HasFiniteLimits T := ⟨fun J _ _ => hasLimitsOfShape_of_reflective N⟩
  have h1 : HasCoproducts.{v} T := ⟨fun ι => hasColimitsOfShape_of_reflective N⟩
  have hLpres : PreservesColimitsOfSize.{v, v} L := adj.leftAdjoint_preservesColimits
  have hcop : ∀ {ι : Type v} {Xs : ι → T} (c : Cofan Xs), IsColimit c → IsUniversalColimit c :=
    fun c hc => isUniversalColimit_of_reflective adj (fun _ hd => isUniversalColimit_presheaf hd) hc
  -- the coproducts of `T` are the images of those of the category of presheaves
  have hι : ∀ {ι : Type v} {Xs : ι → T} (c : Cofan Xs) (_ : IsColimit c),
      ∃ e : c.pt ≅ L.obj (∐ fun i => N.obj (Xs i)), ∀ i,
        c.inj i ≫ e.hom =
          inv (adj.counit.app (Xs i)) ≫ L.map (Sigma.ι (fun i => N.obj (Xs i)) i) := by
    intro ι Xs c hc
    let d : Cofan Xs := Cofan.mk (L.obj (∐ fun i => N.obj (Xs i)))
      fun i => inv (adj.counit.app (Xs i)) ≫ L.map (Sigma.ι (fun i => N.obj (Xs i)) i)
    have hd₀ : IsColimit (Cofan.mk (L.obj (∐ fun i => N.obj (Xs i)))
        fun i => L.map (Sigma.ι (fun i => N.obj (Xs i)) i)) :=
      isColimitCofanMkObjOfIsColimit L _ _ (coproductIsCoproduct _)
    have hd : IsColimit d := Cofan.IsColimit.mk _
      (fun s => Cofan.IsColimit.desc hd₀ fun i => adj.counit.app (Xs i) ≫ s.inj i)
      (fun s i => by
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) (Cofan.IsColimit.fac hd₀ _ i)).trans (by simp))
      fun s m hm => Cofan.IsColimit.hom_ext hd₀ _ _ fun i => by
        rw [Cofan.IsColimit.fac, ← hm i]
        simp [d]
    exact ⟨hc.coconePointUniqueUpToIso hd, fun i => hc.comp_coconePointUniqueUpToIso_hom hd ⟨i⟩⟩
  refine ⟨h0, h1, hcop, fun {ι} Xs => ⟨fun {c} hc i j hij s _ => ?_, fun {c} hc i => ?_⟩,
    fun {R Y} r₁ r₂ hr => ?_, C, fun U => L.obj (yoneda.obj U), ?_⟩
  · obtain ⟨e, he⟩ := hι c hc
    let A := pullback (Sigma.ι (fun i => N.obj (Xs i)) i) (Sigma.ι (fun i => N.obj (Xs i)) j)
    have hLA : IsInitial (L.obj A) := (IsInitial.ofCoproductDisjoint hij).isInitialObj L A
    have hp := (IsPullback.of_hasPullback (Sigma.ι (fun i => N.obj (Xs i)) i)
      (Sigma.ι (fun i => N.obj (Xs i)) j)).map L
    refine isInitial_of_universal hcop hLA (hp.lift (s.fst ≫ inv (adj.counit.app (Xs i)))
      (s.snd ≫ inv (adj.counit.app (Xs j))) ?_)
    rw [Category.assoc, Category.assoc, ← he, ← he, s.condition_assoc]
  · obtain ⟨e, he⟩ := hι c hc
    have h2 : Mono (c.inj i ≫ e.hom) := by rw [he]; infer_instance
    exact mono_of_mono _ e.hom
  · have hN := isEquivalenceRelation_map adj hr
    let d : Cofork (N.map r₁) (N.map r₂) := Cofork.ofπ (coequalizer.π _ _)
      (coequalizer.condition _ _)
    have hd : IsColimit d := coequalizerIsCoequalizer _ _
    have hp := isPullback_presheaf hN hd
    let εR : R ≅ L.obj (N.obj R) := (asIso (adj.counit.app R)).symm
    let εY : Y ≅ L.obj (N.obj Y) := (asIso (adj.counit.app Y)).symm
    have hε : ∀ r : R ⟶ Y, r ≫ εY.hom = εR.hom ≫ L.map (N.map r) := fun r => by
      change r ≫ inv (adj.counit.app Y) = inv (adj.counit.app R) ≫ _
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (adj.counit.naturality r).symm
    have h₁ := hε r₁
    have h₂ := hε r₂
    have hpL := hp.map L
    have hdL := isColimitCoforkMapOfIsColimit L d.condition
      (hd.ofIsoColimit (Cofork.isoCoforkOfπ d))
    let c : Cofork r₁ r₂ := Cofork.ofπ (εY.hom ≫ L.map d.π) (by
      rw [reassoc_of% h₁, reassoc_of% h₂, ← L.map_comp, d.condition, L.map_comp])
    have hc : IsColimit c := Cofork.IsColimit.mk _
      (fun s => Cofork.IsColimit.desc hdL (εY.inv ≫ s.π) (by
        rw [← cancel_epi εR.hom, ← reassoc_of% h₁, ← reassoc_of% h₂]
        simp [s.condition]))
      (fun s => by
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) (Cofork.IsColimit.π_desc' hdL _ _)).trans (by simp))
      fun s m hm => Cofork.IsColimit.hom_ext hdL (by
        rw [Cofork.IsColimit.π_desc', ← hm]
        simp [c])
    refine isUniversallyEffectiveEquivalenceRelation_of_isUniversalColimit hr (c := c) ?_
      (isUniversalColimit_of_reflective adj (fun _ hd' => isUniversalColimit_presheaf hd') hc)
    exact IsPullback.of_iso hpL εR.symm εY.symm εY.symm (Iso.refl _) (by simp [εR, εY])
      (by simp [εR, εY]) (by simp [c]) (by simp [c])
  · intro E F f g h
    refine N.map_injective ?_
    ext U x
    have h' := (ObjectProperty.ofObj_le_iff _ _).1 (h · ·) U.unop
      ((adj.homEquiv _ _).symm (yonedaEquiv.symm x))
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm] at h'
    have h'' := congrArg yonedaEquiv ((adj.homEquiv _ _).symm.injective h')
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h''

end LeanPool.GiraudTheorem
