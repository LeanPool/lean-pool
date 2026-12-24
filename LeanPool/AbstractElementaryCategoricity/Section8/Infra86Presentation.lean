/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Working
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Order

/-! # Infra86 presentation -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The retained template value on a well-order of a selected size. -/
noncomputable def Infra86Ready.presentationPair {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    MarkedPair K S W P :=
  source.source.data.val source.source.vertexLS source.source.boundedArity
    source.source.allDominated I (hI ▸ ready.template_levels hμ)

omit [CategoricalUnbounded K] in
theorem Infra86Ready.presentationPair_level {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    (ready.presentationPair hμ I hI).μ = μ := by
  simpa [presentationPair, Template83G.val] using hI

omit [CategoricalUnbounded K] in
theorem Infra86Ready.presentationIso_exists {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    ∃ a : MarkedArrow K S W P (ready.presentationPair hμ I hI) (ready.canonicalPair hR hμ),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (a.onY.onVertex v) := by
  apply source.presentIso
  · rw [ready.presentationPair_level hμ I hI]
    exact ready.template_levels hμ
  · rw [ready.presentationPair_level hμ I hI, ready.canonicalPair_level hR hμ]

/-- The comparison isomorphism for the two vertex presentations at the chosen eligible level. -/
noncomputable def Infra86Ready.presentationIso {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    MarkedArrow K S W P (ready.presentationPair hμ I hI) (ready.canonicalPair hR hμ) :=
  Classical.choose (ready.presentationIso_exists hR hμ I hI)

omit [CategoricalUnbounded K] in
theorem Infra86Ready.presentationIso_bijective {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    (∀ v, Function.Bijective ((ready.presentationIso hR hμ I hI).onX.onVertex v)) ∧
    (∀ v, Function.Bijective ((ready.presentationIso hR hμ I hI).onY.onVertex v)) :=
  Classical.choose_spec (ready.presentationIso_exists hR hμ I hI)

/-- Identify each value of the retained term template with the canonical pair. -/
noncomputable def Infra86Ready.presentationEquiv {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ)
    (v : S.doubled.Vertex) :
    ((source.source.data.F.present I).obj v).carrier ≃[K.τ]
      ((ready.canonicalPair hR hμ).asDoubled.obj v).carrier := by
  let a := ready.presentationIso hR hμ I hI
  have ha := ready.presentationIso_bijective hR hμ I hI
  cases v with
  | inl v =>
    have e : ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem (ready.presentationPair hμ I hI).hμ
          (ready.presentationPair hμ I hI).X).obj v).carrier := by
      exact source.source.data.eX I (hI ▸ ready.template_levels hμ) v
    exact (MarkedPairScheme.equivOfBijective (a.onX.onVertex v) (ha.1 v)).comp e
  | inr v =>
    have e : ((source.source.data.F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((W.asSystem (ready.presentationPair hμ I hI).hμ
          (ready.presentationPair hμ I hI).Y).obj v).carrier := by
      exact source.source.data.eY I (hI ▸ ready.template_levels hμ) v
    exact (MarkedPairScheme.equivOfBijective (a.onY.onVertex v) (ha.2 v)).comp e

omit [CategoricalUnbounded K] in
theorem Infra86Ready.presentationEquiv_edge {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ)
    {i j : S.doubled.Vertex} (h : S.doubled.specified i j)
    (x : ((source.source.data.F.present I).obj i).carrier) :
    (ready.canonicalPair hR hμ).asDoubled.edge h (ready.presentationEquiv hR hμ I hI i x) =
      ready.presentationEquiv hR hμ I hI j ((source.source.data.F.present I).edge h x) := by
  let a := ready.presentationIso hR hμ I hI
  have hp := source.source.data.hpres I (hI ▸ ready.template_levels hμ)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (ready.canonicalPair hR hμ).asDoubled.edge h
          (a.onX.onVertex i (source.source.data.eX I _ i x)) =
        a.onX.onVertex j (source.source.data.eX I _ j ((source.source.data.F.present I).edge h x))
      rw [← hp.2.1 i j h x]
      exact (DFunLike.congr_fun (a.onX.comm h) _).symm
    | inr j =>
      have hij : i = j := h
      subst j
      change (ready.canonicalPair hR hμ).incl.onVertex i
          (a.onX.onVertex i (source.source.data.eX I _ i x)) =
        a.onY.onVertex i (source.source.data.eY I _ i ((source.source.data.F.present I).edge
          (i := Sum.inl i) (j := Sum.inr i) rfl x))
      rw [← hp.1 i x]
      exact (DFunLike.congr_fun (congrArg (fun f => f.onVertex i) a.comm)
        (source.source.data.eX I _ i x)).symm
  | inr i =>
    cases j with
    | inl j => exact False.elim h
    | inr j =>
      change (ready.canonicalPair hR hμ).asDoubled.edge h
          (a.onY.onVertex i (source.source.data.eY I _ i x)) =
        a.onY.onVertex j (source.source.data.eY I _ j ((source.source.data.F.present I).edge h x))
      rw [← hp.2.2 i j h x]
      exact (DFunLike.congr_fun (a.onY.comm h) _).symm

include hW harr hiso in
omit [CategoricalUnbounded K] in
/-- Substitution along an order embedding is a marked arrow between presentations. -/
theorem Infra86Ready.presentation_arrow
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
    (f : I ↪o J) :
    ∃ a : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν),
      ∀ v x, a.asDoubled.onVertex v (ready.presentationEquiv hR hμ I hI v x) =
        ready.presentationEquiv hR hν J hJ v ((source.source.data.F.onOrder f).onVertex v x) := by
  let aI := ready.presentationIso hR hμ I hI
  let aJ := ready.presentationIso hR hν J hJ
  have hbij := ready.presentationIso_bijective hR hμ I hI
  let D := source.toLemma83Data hW harr hiso
  obtain ⟨b, hbX, hbY⟩ :=
    D.arrows I J f (hI ▸ ready.template_levels hμ) (hJ ▸ ready.template_levels hν)
  let a := infra82MarkedCompGeneral (infra82MarkedCompGeneral
    (aI.inverse hbij.1 hbij.2) b) aJ
  refine ⟨a, ?_⟩
  intro v x
  cases v with
  | inl v =>
    change aJ.onX.onVertex v (b.onX.onVertex v
        ((aI.inverse hbij.1 hbij.2).onX.onVertex v
          (aI.onX.onVertex v (source.source.data.eX I _ v x)))) =
      aJ.onX.onVertex v (source.source.data.eX J _ v ((source.source.data.F.onOrder f).onVertex _
        x))
    have hinv := infra_79s_invArrow_left aI.onX hbij.1 v (source.source.data.eX I _ v x)
    exact congrArg (aJ.onX.onVertex v) ((congrArg (b.onX.onVertex v) hinv).trans (hbX v x))
  | inr v =>
    change aJ.onY.onVertex v (b.onY.onVertex v
        ((aI.inverse hbij.1 hbij.2).onY.onVertex v
          (aI.onY.onVertex v (source.source.data.eY I _ v x)))) =
      aJ.onY.onVertex v (source.source.data.eY J _ v ((source.source.data.F.onOrder f).onVertex _
        x))
    have hinv := infra_79s_invArrow_left aI.onY hbij.2 v (source.source.data.eY I _ v x)
    exact congrArg (aJ.onY.onVertex v) ((congrArg (b.onY.onVertex v) hinv).trans (hbY v x))

omit [CategoricalUnbounded K] in
/-- Term diagrams are natural: amalgamate the two well-orders over the support. -/
theorem Infra86Ready.presentation_natural
    (fs : source.source.data.F.FiniteSupport)
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
    {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → S.doubled.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    ready.diagramEq hR hW harr hiso hμ hν
      (fun i => ⟨v i, ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, ready.presentationEquiv hR hν J hJ (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩) := by
  classical
  obtain ⟨L₀, _, _, F, H, hFH⟩ :=
    exists_wellOrder_amalgam (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ
  obtain ⟨κ, hbound, hκ⟩ := ready.subclass.2.1 (max #L₀ ℵ₀)
  let L : Type u := L₀ ⊕ₗ κ.ord.ToType
  have : Nonempty L := ⟨toLex (Sum.inl (F (Classical.arbitrary I)))⟩
  have hL : #L = κ := by
    change #(L₀ ⊕ κ.ord.ToType) = κ
    rw [mk_sum, lift_id, lift_id, mk_ord_toType]
    exact Cardinal.add_eq_right ((le_max_right _ _).trans hbound)
      ((le_max_left _ _).trans hbound)
  let incl : L₀ ↪o L := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  let fI := F.trans incl
  let fJ := H.trans incl
  have hμκ : μ ≤ κ := by
    rw [← hI, ← hL]
    exact Cardinal.mk_le_of_injective fI.injective
  have hνκ : ν ≤ κ := by
    rw [← hJ, ← hL]
    exact Cardinal.mk_le_of_injective fJ.injective
  obtain ⟨aI, haI⟩ := ready.presentation_arrow hR hW harr hiso hμ hκ I L hI hL fI
  obtain ⟨aJ, haJ⟩ := ready.presentation_arrow hR hW harr hiso hν hκ J L hJ hL fJ
  let xs : α → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled :=
    fun i => ⟨v i, ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i))⟩
  let ys : α → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled :=
    fun i => ⟨v i, ready.presentationEquiv hR hν J hJ (v i) (fs.realize (v i)
      ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
        fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩
  have dI := ready.diagramEq_preserved hR hW harr hiso hμ hκ aI xs hαμ (hαμ.trans_le hμκ)
  have dJ := ready.diagramEq_preserved hR hW harr hiso hν hκ aJ ys hαν (hαν.trans_le hνκ)
  have hmid : (fun i => aI.asDoubled.mapOcc (xs i)) =
      (fun i => aJ.asDoubled.mapOcc (ys i)) := by
    funext i
    change (⟨v i, aI.asDoubled.onVertex (v i)
      (ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i)))⟩ :
      Occurrence K S.doubled (ready.canonicalPair hR hκ).asDoubled) =
      ⟨v i, aJ.asDoubled.onVertex (v i) (ready.presentationEquiv hR hν J hJ (v i)
        (fs.realize (v i) ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩))⟩
    rw [haI, haJ, fs.realize_map, fs.realize_map]
    congr 3
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    exact congrArg incl (hFH ⟨(t i).pos a, hU i a⟩)
  exact ready.diagramEq_trans hR hW harr hiso hμ hκ hν xs
    (fun i => aI.asDoubled.mapOcc (xs i)) ys dI
    (hmid.symm ▸ ready.diagramEq_symm hR hW harr hiso hν hκ ys
      (fun i => aJ.asDoubled.mapOcc (ys i)) dJ)

omit [CategoricalUnbounded K] in
theorem Infra86Ready.hasTermPresentations :
    HasTermPresentations (ready.workingScheme hR hW harr hiso) := by
  obtain ⟨fs, _⟩ := infra_84_source_strip_finite_support source hW harr hiso
  constructor
  · exact ⟨fs⟩
  · refine ⟨fs, (fun {μ} hμ I [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI => PUnit.unit),
      (fun {μ} hμ I [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI v =>
        ready.presentationEquiv hR hμ I hI v), ?_, ?_, ?_, ?_⟩
    · intro μ hμ I _ _ _ hI i j h x
      exact ready.presentationEquiv_edge hR hμ I hI h x
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
      obtain ⟨a, ha⟩ := ready.presentation_arrow hR hW harr hiso hμ hν I J hI hJ f
      exact ⟨a.asDoubled, ⟨a, rfl⟩, ha⟩
    · intro μ hμ X
      have : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
      refine ⟨μ.ord.ToType, inferInstance, inferInstance, inferInstance, Cardinal.mk_ord_toType μ,
        SystemArrow.refl _, ?_⟩
      exact ⟨MarkedPair.doubledPermitted_refl _, fun _ => Function.bijective_id⟩
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
      exact ready.presentation_natural hR hW harr hiso fs hμ hν I J hI hJ
        hαμ hαν v t U hU ρ

end
end AEC
