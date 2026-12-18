/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.NamedDescriptors
public import LeanPool.AbstractElementaryCategoricity.Section8.FixedPrefixPresentation
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso

/-! # Named root scheme -/

@[expose] public section

namespace AEC.NamedChain

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
  (L : Levels D) (d : Descriptor D L.κ)

theorem names_lt : #(d.S ⊕ D.M0.carrier) < L.κ := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.add_le_of_le L.baseInf
    ((Cardinal.mk_set_le _).trans (Cardinal.mk_out _).le) D.card_eq.le).trans_lt L.above

/-- The one-vertex scheme of models containing the fixed named descriptor. -/
noncomputable abbrev baseScheme :=
  (singleModelDataOfCategorical K).scheme.namedWorkingScheme
    (hμ0 := L.hκ.mem_eligible) d.G (fun j => d.G.occ (d.names j)) L.T L.eligible
    (names_lt L d) L.tail (fun μ h => (L.closed μ h).1.le)

/-- Use the chosen template to present objects of the named one-vertex scheme. -/
noncomputable abbrev W (F : TermTemplate K oneVertexShape) := (baseScheme L d).withTemplate F

/-- The distinguished data recording the named points on the named scheme. -/
def marks (F : TermTemplate K oneVertexShape) : DistinguishedData (W L d F) where
  Label := d.S ⊕ D.M0.carrier
  idx _ := d.S ⊕ D.M0.carrier
  lab _ i := i
  dat X := X.names

theorem arrows (F : TermTemplate K oneVertexShape) : Section8Arrows (W L d F) (marks L d F) := by
  intro μ ν hμ hν X Y f
  constructor
  · intro hf
    exact ⟨f.onVertex_strong, Equiv.refl _, fun i => ⟨rfl, (hf.2 i).symm⟩⟩
  · rintro ⟨_, e, he⟩
    refine ⟨trivial, fun i => ?_⟩
    obtain ⟨hi : e i = i, hv⟩ := he i
    change f.mapOcc (X.names i) = Y.names (e i) at hv
    rw [hi] at hv
    exact hv.symm

theorem iso (F : TermTemplate K oneVertexShape) : ComponentwiseIso (W L d F) :=
  fun _ _ _ => ⟨fun h => ⟨⟨trivial, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- First name the joint diagram by 5.7; then fix those labelled entries in the
presentation. Neither change of template changes the objects or their arrows. -/
theorem exists_template :
    ∃ F, IsWorkingPackage (W L d F) ∧ DDFixedPres (W L d F) (marks L d F) := by
  let P := singleModelDataOfCategorical K
  obtain ⟨I, lo, ne, pres⟩ := P.scheme.hasTermPresentations_named P.isWorkingPackage
    (hμ0 := L.hκ.mem_eligible) d.G (fun j => d.G.occ (d.names j)) L.T L.eligible
    (names_lt L d) L.tail (fun μ h => (L.closed μ h).1.le)
  let F₀ := P.scheme.template.withFixedSupport I
  have pkg : IsWorkingPackage (W L d F₀) := isWorkingPackage_of_core
    ((baseScheme L d).isWorkingPackageCore_withTemplate F₀
      (P.scheme.isWorkingPackageCore_namedWorkingScheme P.isWorkingPackage
        (hμ0 := L.hκ.mem_eligible) d.G _ L.T L.eligible _ _ _)) pres
  obtain ⟨J, loJ, neJ, pkg', fixed⟩ := (marks L d F₀).exists_fixedPrefix pkg
    (fun X Y f hf => ((arrows L d F₀ X Y f).mp hf).2) (fun _ => Function.injective_id)
  exact ⟨F₀.withFixedSupport J, pkg', fixed⟩

variable {L d} {F : TermTemplate K oneVertexShape}

theorem object_nonempty (μ : Cardinal.{u}) (hμ : μ ∈ L.T) :
    Nonempty ((W L d F).Object μ hμ) := by
  let P := singleModelDataOfCategorical K
  obtain ⟨Y⟩ := P.nonempty_object (L.eligible.1 hμ)
  obtain ⟨j, hj⟩ := P.exists_order_arrow L.hκ.mem_eligible (L.eligible.1 hμ)
    (lvlOrder L.κ) (lvlOrder μ) d.G Y (lvlEmb (L.tail μ hμ))
    (mk_lvlOrder L.hκ.1.le) (mk_lvlOrder (L.closed μ hμ).1.le)
  exact ⟨⟨Y, fun i => Y.occ (j (d.names i)), P.diagramEq_of_strong L.hκ.mem_eligible
    (L.eligible.1 hμ) d.G Y j hj d.names (names_lt L d) ((names_lt L d).trans_le (L.tail μ hμ))⟩⟩

/-- Every realization of the named diagram is an image of the coded hull, on the
specified entries. The hull itself need not belong to the named scheme's levels. -/
theorem place {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X : (W L d F).Object μ hμ) :
    ∃ j : Language.Embedding K.τ d.G.model.carrier X.base.model.carrier,
      K.Strong j ∧ ∀ i, j (d.names i) = (X.names i).2 := by
  let P := singleModelDataOfCategorical K
  have h := (names_lt L d).trans_le (L.tail μ hμ)
  obtain ⟨k, hk⟩ := P.exists_order_arrow L.hκ.mem_eligible (L.eligible.1 hμ)
    (lvlOrder L.κ) (lvlOrder μ) d.G X.base (lvlEmb (L.tail μ hμ))
    (mk_lvlOrder L.hκ.1.le) (mk_lvlOrder (L.closed μ hμ).1.le)
  have h₁ := P.diagramEq_of_strong L.hκ.mem_eligible (L.eligible.1 hμ) d.G X.base
    k hk d.names (names_lt L d) h
  obtain ⟨e, he⟩ := (P.diagramEq_iff_equiv (L.eligible.1 hμ) X.base X.base
    (fun i => k (d.names i)) (fun i => (X.names i).2) h).mp (h₁.symm.trans X.realizes)
  exact ⟨e.toEmbedding.comp k, K.strong_trans _ _ hk (strong_of_equiv K e X.base.mem), he⟩

/-- Read the distinguished copy of the minimal base in an eligible object. -/
noncomputable def copy {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X : (W L d F).Object μ hμ) :=
  (Classical.choose (place (F := F) X)).comp d.copy

theorem copy_strong {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X : (W L d F).Object μ hμ) :
    K.Strong (copy (F := F) X) :=
  K.strong_trans _ _ d.strong (Classical.choose_spec (place (F := F) X)).1

theorem copy_eq {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X : (W L d F).Object μ hμ) (m) :
    copy (F := F) X m = (X.names (.inr m)).2 :=
  (Classical.choose_spec (place (F := F) X)).2 (.inr m)

theorem provides {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X : (W L d F).Object μ hμ)
    (hd : Anchored L d) : Provides D.lam0 L.τ (fun i => (X.names (.inl i)).2) := by
  obtain ⟨j, hj, hjn⟩ := place (F := F) X
  have h := hd X.base.model j hj (X.base.card.symm ▸ hμ)
  exact (funext fun i => hjn (.inl i)) ▸ h

/-- Pointed categoricity, including the list, takes any named base at the level of
the witness onto `A`. This is an isomorphism, not merely an embedding. -/
theorem match_iso {A B : PointedModel K D} {f : Language.Embedding K.τ A.M.carrier B.M.carrier}
    {a : B.M.carrier} (ha : Matches L d A B f a) {μ : Cardinal.{u}} {hμ : μ ∈ L.T}
    (hA : Model.card A.M = μ) (X : (W L d F).Object μ hμ) :
    ∃ e : X.base.model.carrier ≃[K.τ] A.M.carrier,
      e.toEmbedding.comp (copy (F := F) X) = A.copy ∧
      MajorityPrescribed (B := X.base.model) (N := B.M) K D.lam0 L.τ
        (fun i => (X.names (.inl i)).2) (f.comp e.toEmbedding) a := by
  let P := singleModelDataOfCategorical K
  obtain ⟨j, hj, hjm, hp⟩ := ha
  have hm := K.strong_mem_cod _ A.copy_strong
  let Y := SMObject.ofModel A.M hm hA
  let w := SMObject.ofModelEquiv A.M hm hA
  let k := w.toEmbedding.comp j
  have hk : K.Strong k := K.strong_trans _ _ hj (strong_of_equiv K w hm)
  have h := (names_lt L d).trans_le (L.tail μ hμ)
  have h₁ := P.diagramEq_of_strong L.hκ.mem_eligible (L.eligible.1 hμ) d.G Y
    k hk d.names (names_lt L d) h
  have h₂ : P.DiagramEq L.hκ.mem_eligible (L.eligible.1 hμ) d.G X.base d.names
      (fun i => (X.names i).2) := X.realizes
  obtain ⟨s, hs⟩ := (P.diagramEq_iff_equiv (L.eligible.1 hμ) X.base Y _ _ h).mp (h₂.symm.trans h₁)
  let e := w.symm.comp s
  have he (i) : e (X.names i).2 = j (d.names i) := by
    change w.symm (s _) = _
    rw [hs]; exact w.symm_apply_apply _
  refine ⟨e, ?_, MajorityPrescribed.comp e.toEmbedding (fun i => he (.inl i)) hp⟩
  ext m
  change e (copy (F := F) X m) = _
  rw [copy_eq, he]
  exact DFunLike.congr_fun hjm m

end AEC.NamedChain
