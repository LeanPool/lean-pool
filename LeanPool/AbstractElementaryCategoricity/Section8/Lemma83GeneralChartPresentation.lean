/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.NaturalPresentationT
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ChartsSizeGeneral

/-!
The natural presentation of the base template after pulling it back along the chart-colimit order.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal
open Charts83G

theorem chPullPointPattern {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (fs : W.template.FiniteSupport) {I J : Type u} [LinearOrder I] [LinearOrder J]
    [Nonempty I] [Nonempty J] {α : Type u}
    (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (ChPullLabel Hc fs (v i))
      (fun a => a.stage + 1) I)
    (U : Set I) (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J)
    {i j : α}
    (a : Fin (fs.arity (v i) (t i).label.term.label))
    (b : Fin (fs.arity (v j) (t j).label.term.label)) :
    (chPointMap Hc 0 (t i).label.stage (t i).pos (t i).increasing
      ((t i).label.term.pos a) =
      chPointMap Hc 0 (t j).label.stage (t j).pos (t j).increasing
        ((t j).label.term.pos b) ↔
      chPointMap Hc 0 (t i).label.stage
        (fun k => ρ ⟨(t i).pos k, hU i k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t i).increasing h)))
        ((t i).label.term.pos a) =
      chPointMap Hc 0 (t j).label.stage
        (fun k => ρ ⟨(t j).pos k, hU j k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t j).increasing h)))
        ((t j).label.term.pos b)) ∧
    (chPointMap Hc 0 (t i).label.stage (t i).pos (t i).increasing
      ((t i).label.term.pos a) <
      chPointMap Hc 0 (t j).label.stage (t j).pos (t j).increasing
        ((t j).label.term.pos b) ↔
      chPointMap Hc 0 (t i).label.stage
        (fun k => ρ ⟨(t i).pos k, hU i k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t i).increasing h)))
        ((t i).label.term.pos a) <
      chPointMap Hc 0 (t j).label.stage
        (fun k => ρ ⟨(t j).pos k, hU j k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t j).increasing h)))
        ((t j).label.term.pos b)) := by
  let stage : Bool → ℕ
    | false => (t i).label.stage
    | true => (t j).label.stage
  let point : ∀ z : Bool, G Hc 0 (stage z)
    | false => (t i).label.term.pos a
    | true => (t j).label.term.pos b
  let q : ∀ z : Bool, Fin (stage z + 1) → I
    | false => (t i).pos
    | true => (t j).pos
  let qU : ∀ z : Bool, Fin (stage z + 1) → ↥U
    | false => fun k => ⟨(t i).pos k, hU i k⟩
    | true => fun k => ⟨(t j).pos k, hU j k⟩
  let r : ∀ z : Bool, Fin (stage z + 1) → J
    | false => ρ ∘ qU false
    | true => ρ ∘ qU true
  have hq : ∀ z, StrictMono (q z) := by
    intro z
    cases z
    · exact (t i).increasing
    · exact (t j).increasing
  have hr : ∀ z, StrictMono (r z) := by
    intro z
    cases z
    · exact ρ.strictMono.comp (by
        intro k l h
        exact (t i).increasing h)
    · exact ρ.strictMono.comp (by
        intro k l h
        exact (t j).increasing h)
  have heq : ∀ z z' k l, q z k = q z' l ↔ r z k = r z' l := by
    intro z z' k l
    cases z <;> cases z'
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
  have hlt : ∀ z z' k l, q z k < q z' l ↔ r z k < r z' l := by
    intro z z' k l
    cases z <;> cases z'
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
  have hpat := chPointMap_pattern (Hc := Hc) (α := Bool) (I := I)
    stage point q r hq hr heq hlt
  exact ⟨hpat.1 false true, hpat.2 false true⟩

/-- Choose the size and padding witnesses for the pulled-back base chart. -/
noncomputable def chPullChartData
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)
    {I : Type u} [LinearOrder I]
    (hI : IsPadded I) (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    {_h : #(Charts83G.Ch Hc 0 I) = #I // IsPadded (Charts83G.Ch Hc 0 I)} := by
  obtain ⟨hcard, hpadded⟩ := infra_83_charts_size_padded Hc I hI h0 hL 0
  exact ⟨hcard, hpadded⟩

/-- The scheme object presented by the order of the pulled-back base chart. -/
noncomputable def chPullPresentationObject
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] (hI : #I = μ) :
    (W.restrictEligible T hT.1 hT.2).Object μ hμ := by
  have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
  have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
  let d := chPullChartData Hc Fact.out h0 hL
  let CI := Charts83G.Ch Hc 0 I
  haveI : Nonempty CI := ⟨(charts83_coord_emb Hc 0 I).some (Classical.choice inferInstance)⟩
  haveI : Fact (IsPadded CI) := ⟨d.property⟩
  exact N.pres (hT.1 hμ) CI (d.val.trans hI)

/-- The vertexwise model isomorphism comparing the pulled-back base chart with the scheme
presentation. -/
noncomputable def chPullPresentationEquiv
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] (hI : #I = μ)
    (v : S.Vertex) :
    ((chPullTemplate Hc).present I).obj v |>.carrier ≃[K.τ]
      (((W.restrictEligible T hT.1 hT.2).asSystem hμ
        (chPullPresentationObject Hc fs N T hT hLang hμ I hI)).obj v).carrier := by
  have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
  have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
  let d := chPullChartData Hc Fact.out h0 hL
  let CI := Charts83G.Ch Hc 0 I
  haveI : Nonempty CI := ⟨(charts83_coord_emb Hc 0 I).some (Classical.choice inferInstance)⟩
  haveI : Fact (IsPadded CI) := ⟨d.property⟩
  exact N.e (hT.1 hμ) CI (d.val.trans hI) v

/-- Pull back a natural presentation through the chart-colimit order on an unbounded tail where
the chart language is smaller than every level. -/
noncomputable def chPullNaturalPresentation
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ) :
    General.NaturalPresentationT (W.restrictEligible T hT.1 hT.2)
      (chPullTemplate Hc) (chPullFS Hc fs) (fun I _ => IsPadded I) := by
  classical
  let W' := W.restrictEligible T hT.1 hT.2
  refine
    { adm_mono := ?_
      adm_padded := fun _ _ hI => hI
      pres := ?_
      e := ?_
      e_edge := ?_
      arrow := ?_
      natural := ?_ }
  · intro I J _ _ hI f hcard
    exact General.isPadded_of_embedding hI f hcard
  · intro μ hμ I _ _ _ hI
    exact chPullPresentationObject Hc fs N T hT hLang hμ I hI
  · intro μ hμ I _ _ _ hI v
    exact chPullPresentationEquiv Hc fs N T hT hLang hμ I hI v
  · intro μ hμ I _ _ _ hI i j h x
    have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    let d := chPullChartData Hc Fact.out h0 hL
    let CI := Charts83G.Ch Hc 0 I
    have : Nonempty CI := ⟨(charts83_coord_emb Hc 0 I).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨d.property⟩
    exact N.e_edge (hT.1 hμ) CI (d.val.trans hI) h x
  · intro μ ν hμ hν I J _ _ _ _ hIadm hJadm f hI hJ
    have hI0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hJ0 : ℵ₀ ≤ #J := by rw [hJ]; exact W.eligible_infinite ν (hT.1 hν)
    have hIL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    have hJL : SL.L.card ≤ #J := by rw [hJ]; exact (hLang ν hν).le
    obtain ⟨hIC, hIp⟩ := infra_83_charts_size_padded Hc I Fact.out hI0 hIL 0
    obtain ⟨hJC, hJp⟩ := infra_83_charts_size_padded Hc J Fact.out hJ0 hJL 0
    let CI := Charts83G.Ch Hc 0 I
    let CJ := Charts83G.Ch Hc 0 J
    have : Nonempty CI := ⟨(charts83_coord_emb Hc 0 I).some (Classical.choice inferInstance)⟩
    have : Nonempty CJ := ⟨(charts83_coord_emb Hc 0 J).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨hIp⟩
    have : Fact (IsPadded CJ) := ⟨hJp⟩
    exact N.arrow (hT.1 hμ) (hT.1 hν) CI CJ (chMap Hc 0 f)
      (hIC.trans hI) (hJC.trans hJ)
  · intro μ ν hμ hν I J _ _ _ _ hIadm hJadm hI hJ α hαμ hαν v t U hU ρ
    change μ ∈ T at hμ
    change ν ∈ T at hν
    have hI0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hJ0 : ℵ₀ ≤ #J := by rw [hJ]; exact W.eligible_infinite ν (hT.1 hν)
    have hIL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    have hJL : SL.L.card ≤ #J := by rw [hJ]; exact (hLang ν hν).le
    obtain ⟨hIC, hIp⟩ := infra_83_charts_size_padded Hc I Fact.out hI0 hIL 0
    obtain ⟨hJC, hJp⟩ := infra_83_charts_size_padded Hc J Fact.out hJ0 hJL 0
    let CI := Charts83G.Ch Hc 0 I
    let CJ := Charts83G.Ch Hc 0 J
    have : Nonempty CI := ⟨(charts83_coord_emb Hc 0 I).some (Classical.choice inferInstance)⟩
    have : Nonempty CJ := ⟨(charts83_coord_emb Hc 0 J).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨hIp⟩
    have : Fact (IsPadded CJ) := ⟨hJp⟩
    let β := Σ i, Fin (fs.arity (v i) ((t i).label.term.label))
    let upos (i : α) : Fin ((t i).label.stage + 1) → ↥U :=
      fun k => ⟨(t i).pos k, hU i k⟩
    have hupos (i : α) : StrictMono (upos i) := by
      intro k l h
      exact (t i).increasing h
    let moved (i : α) : SupportTerm (ChPullLabel Hc fs (v i))
        (fun a => a.stage + 1) J :=
      ⟨(t i).label, ρ ∘ upos i, ρ.strictMono.comp (hupos i)⟩
    let src (z : β) : CI :=
      (chPullTerm Hc fs (v z.1) (t z.1)).pos z.2
    let tgt (z : β) : CJ :=
      (chPullTerm Hc fs (v z.1) (moved z.1)).pos z.2
    let Uc : Set CI := Set.range src
    let choose (x : Uc) : β := Classical.choose (Set.mem_range.mp x.2)
    have hchoose (x : Uc) : src (choose x) = x.1 :=
      Classical.choose_spec (Set.mem_range.mp x.2)
    have hpatEq (z w : β) : src z = src w ↔ tgt z = tgt w := by
      rcases z with ⟨i, a⟩
      rcases w with ⟨j, b⟩
      exact (chPullPointPattern (Hc := Hc) fs v t U hU ρ a b).1
    have hpatLt (z w : β) : src z < src w ↔ tgt z < tgt w := by
      rcases z with ⟨i, a⟩
      rcases w with ⟨j, b⟩
      exact (chPullPointPattern (Hc := Hc) fs v t U hU ρ a b).2
    let gfun (x : Uc) : CJ := tgt (choose x)
    have hgfun : StrictMono gfun := by
      intro x y hxy
      apply (hpatLt (choose x) (choose y)).1
      rw [hchoose x, hchoose y]
      exact hxy
    let γ : Uc ↪o CJ := OrderEmbedding.ofStrictMono gfun hgfun
    have hγ (z : β) :
        γ ⟨src z, ⟨z, rfl⟩⟩ = tgt z := by
      change tgt (choose ⟨src z, ⟨z, rfl⟩⟩) = tgt z
      exact (hpatEq (choose ⟨src z, ⟨z, rfl⟩⟩) z).1
        (hchoose ⟨src z, ⟨z, rfl⟩⟩)
    let mappedTerms : (i : α) →
        SupportTerm (fs.Lab (v i)) (fs.arity (v i)) (Charts83G.Ch Hc 0 J) :=
      fun i =>
        ⟨(chPullTerm Hc fs (v i) (t i)).label,
          (fun a => γ ⟨(chPullTerm Hc fs (v i) (t i)).pos a,
            ⟨⟨i, a⟩, rfl⟩⟩),
          γ.strictMono.comp (chPullTerm Hc fs (v i) (t i)).increasing⟩
    have hterms :
        (fun i => chPullTerm Hc fs (v i) (moved i)) =
        mappedTerms := by
      funext i
      exact SupportTerm.ext_of_label_eq rfl
        (fun a => by
          change tgt ⟨i, a⟩ = γ ⟨src ⟨i, a⟩, _⟩
          exact (hγ ⟨i, a⟩).symm)
    have hICard := hIC.trans hI
    have hJCard := hJC.trans hJ
    have hnat := N.natural (hT.1 hμ) (hT.1 hν) CI CJ hICard hJCard
      hαμ hαν v (fun i => chPullTerm Hc fs (v i) (t i)) Uc
      (by intro i a; exact ⟨⟨i, a⟩, rfl⟩) γ
    change W'.DiagramEq
      (X := chPullPresentationObject Hc fs N T hT hLang hμ I hI)
      (Y := chPullPresentationObject Hc fs N T hT hLang hν J hJ)
      (fun i => ⟨v i,
        chPullPresentationEquiv Hc fs N T hT hLang hμ I hI (v i)
          ((chPullFS Hc fs).realize (v i) (t i))⟩)
      (fun i => ⟨v i,
        chPullPresentationEquiv Hc fs N T hT hLang hν J hJ (v i)
          ((chPullFS Hc fs).realize (v i) (moved i))⟩)
    dsimp [chPullPresentationObject, chPullPresentationEquiv, chPullFS]
    have htarget :
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (chPullTerm Hc fs (v i) (moved i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) =
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (mappedTerms i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) := by
      funext i
      congr 2
      exact congrArg (fs.realize (v i)) (congrFun hterms i)
    have hsource :
        (fun i => (⟨v i, N.e (hT.1 hμ) CI hICard (v i)
          (fs.realize (v i) (chPullTerm Hc fs (v i) (t i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hμ) (N.pres (hT.1 hμ) CI hICard)))) =
        (fun i => (⟨v i, N.e (hT.1 hμ) CI hICard (v i)
          (chPullRealize Hc fs (v i) (t i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hμ) (N.pres (hT.1 hμ) CI hICard)))) := by
      funext i
      congr 2
      exact (chPullRealize_eq (Hc := Hc) fs (v i) (t i)).symm
    have htargetPull :
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (chPullRealize Hc fs (v i) (moved i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) =
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (chPullTerm Hc fs (v i) (moved i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) := by
      funext i
      congr 2
      exact chPullRealize_eq (Hc := Hc) fs (v i) (moved i)
    have hnat' := hnat
    rw [← htarget, hsource, ← htargetPull] at hnat'
    exact hnat'

end
end AEC
