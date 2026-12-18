/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84BuiltV
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84BuiltStrip
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84BuiltEmbed
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84BuiltMarg
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Tail
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartPresentation

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Assemble V, the strip, the embeddings, and the marginal into the layout.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The mark remains a prescribed realization after transporting it through two marked arrows. -/
theorem infra84_marked_realizes_composite
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N L) :
    ∃ e : M.bIdx ≃ (P.assign L.hμ L.X).idx,
      SameGaloisType
        (⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
          fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩ :
            TupleOver K S W L.hμ L.X)
        (P.assign L.hμ L.X) e (Equiv.refl _) := by
  let σ := f.markMap.trans g.markMap
  have hmark (j : M.bIdx) :
      (SystemArrow.comp f.onY g.onY).mapOcc (M.b j) = L.b (σ j) := by
    calc
      _ = g.onY.mapOcc (f.onY.mapOcc (M.b j)) := rfl
      _ = g.onY.mapOcc (N.b (f.markMap j)) :=
        congrArg g.onY.mapOcc (f.preserves_mark j)
      _ = L.b (g.markMap (f.markMap j)) := g.preserves_mark (f.markMap j)
      _ = L.b (σ j) := rfl
  let t1 : TupleOver K S W L.hμ L.X :=
    ⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
      fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩
  let tbase := asTuple L.incl L.incl_arrow L.b
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := L.realizes
  let e := σ.trans L.realEq
  refine ⟨e, ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩⟩
  intro i
  have hi : e.symm i = σ.symm (L.realEq.symm i) := by
    simp [e]
  have htv : t1.val (σ.symm (L.realEq.symm i)) = tbase.val (L.realEq.symm i) := by
    change (SystemArrow.comp f.onY g.onY).mapOcc
        (M.b (σ.symm (L.realEq.symm i))) = L.b (L.realEq.symm i)
    simpa [σ] using hmark (σ.symm (L.realEq.symm i))
  change f1.mapOcc (t1.val (e.symm i)) = f2.mapOcc ((P.assign L.hμ L.X).val i)
  rw [hi, htv]
  exact hval i

private theorem extendComparisonAtEqualLevel
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {ν κ μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hκ : κ ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {V : W.Object ν hν} {X : W.Object κ hκ} {C : W.Object μ hμ}
    (hκν : κ = ν)
    (emb : SystemArrow K S (W.asSystem hν V) (W.asSystem hκ X))
    (hemb : W.permitted (X := V) (Y := X) emb)
    (jVC : SystemArrow K S (W.asSystem hν V) (W.asSystem hμ C))
    (extend : ∀ (Y : W.Object ν hν) (f : SystemArrow K S (W.asSystem hν V) (W.asSystem hν Y)),
      W.permitted (X := V) (Y := Y) f →
      ∃ g : SystemArrow K S (W.asSystem hν Y) (W.asSystem hμ C),
        W.permitted (X := Y) (Y := C) g ∧ SystemArrow.comp f g = jVC) :
    ∃ g : SystemArrow K S (W.asSystem hκ X) (W.asSystem hμ C),
      W.permitted (X := X) (Y := C) g ∧ SystemArrow.comp emb g = jVC := by
  subst κ
  exact extend X emb hemb

private theorem markedUpperLayout
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N L) (hlev : L.μ = M.μ) :
    ∃ (Y : W.Object M.μ M.hμ)
      (fY : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem M.hμ Y))
      (fX : SystemArrow K S (W.asSystem L.hμ L.X) (W.asSystem M.hμ Y))
      (_hfY : W.permitted (X := M.Y) (Y := Y) fY)
      (hfX : W.permitted (X := L.X) (Y := Y) fX),
      SystemArrow.comp M.incl fY = SystemArrow.comp (SystemArrow.comp f.onX g.onX) fX ∧
      (∃ e : M.bIdx ≃ (P.assign L.hμ L.X).idx,
        SameGaloisType
          (⟨M.μ, M.hμ, Y, fX, hfX, M.bIdx, fun j => fY.mapOcc (M.b j)⟩ :
            TupleOver K S W L.hμ L.X)
          (P.assign L.hμ L.X) e (Equiv.refl _)) ∧ HEq Y L.Y := by
  rcases L with ⟨μ, hμ, X, Y, incl, hincl, idx, b, e, realizes, dominated⟩
  change μ = M.μ at hlev
  subst μ
  refine ⟨Y, SystemArrow.comp f.onY g.onY, incl, W.comp _ _ f.onY_arrow g.onY_arrow,
    hincl, ?_, infra84_marked_realizes_composite f g, HEq.rfl⟩
  rw [← SystemArrow.comp_assoc, f.comm, SystemArrow.comp_assoc, g.comm,
    ← SystemArrow.comp_assoc]

private theorem comparisonThroughIso
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {ν κ ρ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hκ : κ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {G : W.Object ν hν} {M : W.Object κ hκ} {A : W.Object ρ hρ}
    (iso : SystemArrow K S (W.asSystem hν G) (W.asSystem hρ A))
    (q : SystemArrow K S (W.asSystem hκ M) (W.asSystem hρ A))
    (hiso : ∀ v, Function.Bijective (iso.onVertex v))
    (hq : ∀ v, Function.Bijective (q.onVertex v))
    (hisoPerm : W.permitted (X := G) (Y := A) iso)
    (hqPerm : W.permitted (X := M) (Y := A) q) :
    ∃ p : SystemArrow K S (W.asSystem hν G) (W.asSystem hκ M),
      (∀ v, Function.Bijective (p.onVertex v)) ∧
      W.permitted (X := G) (Y := M) p ∧ SystemArrow.comp p q = iso := by
  obtain ⟨inv, hinv, hqInv⟩ := infra_82_inverse_arrow_general q hq
  let p := SystemArrow.comp iso inv
  have hp : ∀ v, Function.Bijective (p.onVertex v) := fun v =>
    (Function.bijective_iff_has_inverse.mpr ⟨q.onVertex v, hinv v, hqInv v⟩).comp (hiso v)
  have hcomp : SystemArrow.comp p q = iso :=
    SystemArrow.ext fun v => Language.Embedding.ext fun x => hinv v (iso.onVertex v x)
  exact ⟨p, hp, W.coherent p iso q hisoPerm hqPerm
    (fun v => congrArg (fun a : SystemArrow K S _ _ => a.onVertex v) hcomp), hcomp⟩

/-- Assemble aec.tex 3407: `V ≤ C`, the Lemma 8.3 value `(A_{H'}, U_{H'}, b_{H'}) = D.val H'`,
the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip arrow `D.val H → D.val H'`,
`V → A_{H'}` over `A`, and `A_{H'} → C` over `V`. The result is one `Infra84Built`, together
with the `T` and `T'` marginals. It does not compare joint types of tuples from `U`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the layout is claimed on a tail contained in
the Lemma 8.3 tail (aec.tex 3399 "sufficiently closed levels where Lemma 8.3 holds") and in an
amalgamation subclass (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"), the
same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. The concrete
`Infra84TailData` is required here rather than the provenance-erased `Lemma83Conclusion`: the
exact base triangle must be transported through the natural chart presentations of the Lemma 8.3
construction. -/
theorem infra_84_built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (_hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (_hcompIso : ComponentwiseIso W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (source : Infra84TailData W P DD) (hsub : Infra84Subobject W)
    (hstrip : Infra84Strip) (_hembed : Infra84Embed W) (h67 : Infra84Cor67 W) :
    ∃ D : Lemma83Data W P, D = source.toLemma83Data hpack harr hiso ∧
      ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧
      EligibleSubclass W.eligible T ∧ T ⊆ source.source.data.T ∧
      (∀ μ, μ ∈ T → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∃ B : Infra84Built F, B.D = D ∧ Infra84Marg B ∧
          Infra84Built.HasTemplateStep B := by
  let D := source.toLemma83Data hpack harr hiso
  let R := source.source.data.T
  have hR : EligibleSubclass W.eligible R := source.source.data.hTEligible
  obtain ⟨R67, hR67, h67R⟩ := h67 R hR
  have hR67W : EligibleSubclass W.eligible R67 :=
    EligibleSubclass.trans hR67 hR
  let SL := source.source.samples
  let Hc := source.source.hulls
  let fs := SL.fs
  let Tpull := eligibleTail R67 (Order.succ SL.L.card)
  have hTpullW : EligibleSubclass W.eligible Tpull := hR67W.tail _
  have hTailpull : Tail W.eligible Tpull :=
    ⟨hTpullW.1, hTpullW.2.1⟩
  have hLang : ∀ μ, μ ∈ Tpull → SL.L.card < μ := by
    intro μ hμ
    exact (Order.lt_succ _).trans_le hμ.2
  let WpullBase := W.restrictEligible Tpull hTailpull.1 hTailpull.2
  let pullTemplate := Charts83G.chPullTemplate Hc
  let Wpull := WpullBase.withTemplate pullTemplate
  let pullN := chPullNaturalPresentation Hc fs SL.pres Tpull hTailpull hLang
  have hWpull : IsWorkingPackageCore Wpull :=
    WorkingScheme.isWorkingPackageCore_withTemplate WpullBase pullTemplate
      (IsWorkingPackageCore.restrictEligible hpack.core Tpull hTailpull.1 hTailpull.2)
  have hRpull : EligibleSubclass Wpull.eligible Tpull := by
    change EligibleSubclass Tpull Tpull
    exact ⟨subset_rfl, hTpullW.2.1, hTpullW.2.2⟩
  let chartTerms := Classical.choice source.chart.baseTerms
  let Realizes := fun (fs' : Wpull.template.FiniteSupport)
      (N : General.NaturalPresentation Wpull fs' (fun J _ => IsPadded J)) =>
    ∀ {μ} (hμ : μ ∈ Tpull) (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J]
      [Fact (IsPadded J)] (hc : #J = μ) (hJ : #J ∈ D.T),
      ∃ a : SystemArrow K S (W.asSystem (hTailpull.1 hμ) (N.pres hμ J hc))
          (W.asSystem (D.val J hJ).hμ (D.val J hJ).X),
        (∀ v, Function.Bijective (a.onVertex v)) ∧
        (∀ v x, a.onVertex v (N.e hμ J hc v (chartTerms.chartBaseTerm J hJ v x)) =
          D.eX J hJ v x) ∧ W.permitted _ (D.val J hJ).X a
  obtain ⟨TT, hreal⟩ := infra_72_testing_tail_of Wpull hWpull Tpull hRpull
    (Charts83G.chPullFS Hc fs) pullN.toNaturalPresentation Realizes
    (fun hμ J _ _ _ _ hc hJ => infra_84_strip_iso chartTerms hTailpull hLang hμ J hc hJ)
  have hTeligible : EligibleSubclass W.eligible TT.T :=
    EligibleSubclass.trans TT.subclass hTpullW
  have hTail : Tail W.eligible TT.T := ⟨hTeligible.1, hTeligible.2.1⟩
  refine ⟨D, rfl, TT.T, hTail, ?_, hTeligible, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ hμW
    exact source.source.amalgamation μ
      (source.source.data.hTR (hR67.1 ((TT.subclass.1 hμ).1))) hμW
  · intro F hνT hμT
    have hνTpull : F.ν ∈ Tpull := TT.subclass.1 hνT
    have hμTpull : F.μ ∈ Tpull := TT.subclass.1 hμT
    have hνR67 : F.ν ∈ R67 := hνTpull.1
    have hμR67 : F.μ ∈ R67 := hμTpull.1
    have hνR : F.ν ∈ R := hR67.1 hνR67
    have hMR : F.M.μ ∈ R := by rw [F.hM]; exact hνR
    obtain ⟨H⟩ := infra_84_built_V hsub F
    obtain ⟨I, linI, wfI, neI, hI, hcardI, presIso, presX, presY,
      wfI', hI', hcardI', step, hstepX, hstepY⟩ :=
      infra_84_built_strip D hstrip F hνR hMR
    let := linI
    let := wfI
    let := neI
    let I' := stripAppend I (RetFiber F.M.μ)
    let : WellFoundedLT I' := wfI'
    let : Nonempty I' := stripAppend_nonempty I (RetFiber F.M.μ)
    have hlevI : (D.valOf I linI wfI neI hI).μ = F.ν :=
      ((D.values I hI).1.trans hcardI)
    have hlevI' : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.ν :=
      ((D.values I' hI').1.trans hcardI')
    have : Fact (IsPadded I) := infra_67s_padded_of_wf I
    have : Fact (IsPadded I') := infra_67s_padded_of_wf I'
    have hlevIM : (D.valOf I linI wfI neI hI).μ = F.M.μ :=
      hlevI.trans F.hM.symm
    have hlevI'M : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.M.μ :=
      hlevI'.trans F.hM.symm
    have hνP : F.M.μ ∈ Wpull.eligible := F.hM.symm ▸ hνTpull
    have hcardIM : #I = F.M.μ := hcardI.trans F.hM.symm
    have hcardI'M : #I' = F.M.μ := hcardI'.trans F.hM.symm
    let G : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I hcardIM
    let G' : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I' hcardI'M
    let bI (v) :
        ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I).obj v).carrier :=
      chartTerms.chartBaseTerm I hI v
    let bI' (v) :
        ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I').obj v).carrier :=
      chartTerms.chartBaseTerm I' hI' v
    let eI_source (v) :=
      (TT.N.e hνP I hcardIM v).comp (bI v)
    let eI : ∀ v, ((D.template.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier := fun v => by
      change ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier
      exact eI_source v
    let eI' : ∀ v, ((D.template.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier := fun v => by
      change ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier
      exact (TT.N.e hνP I' hcardI'M v).comp (bI' v)
    obtain ⟨isoI, hisoIbij, hisoIterm, hisoIperm⟩ := hreal hνP I hcardIM hI
    obtain ⟨isoI', -, hisoI'term, hisoI'perm⟩ := hreal hνP I' hcardI'M hI'
    let stripEmb : I ↪o I' := stripInl I (RetFiber F.M.μ)
    obtain ⟨u, hu, huN⟩ := TT.N.arrow hνP hνP I I' stripEmb hcardIM hcardI'M
    obtain ⟨p, hp, hpPerm, hpk₀⟩ :=
      comparisonThroughIso (W := W) isoI presIso.onX hisoIbij presX hisoIperm presIso.onX_arrow
    have hstep : SystemArrow.comp isoI step.onX = SystemArrow.comp u isoI' := by
      apply SystemArrow.ext
      intro v
      ext x
      obtain ⟨y, rfl⟩ := (eI v).surjective x
      change step.onX.onVertex v (isoI.onVertex v (eI v y)) =
        isoI'.onVertex v (u.onVertex v (eI v y))
      have huChart : u.onVertex v (eI v y) =
          eI' v ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y) := by
        change u.onVertex v (TT.N.e hνP I hcardIM v (bI v y)) =
          TT.N.e hνP I' hcardI'M v (bI' v ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y))
        exact (huN v (bI v y)).trans (congrArg (TT.N.e hνP I' hcardI'M v)
          (chartTerms.chartBaseTerm_natural I I' stripEmb hI hI' v y).symm)
      rw [huChart]
      exact (congrArg (step.onX.onVertex v) (hisoIterm v y)).trans
        ((hstepX v y).trans (hisoI'term v _).symm)
    have hνMT : F.M.μ ∈ Tpull := F.hM.symm ▸ hνTpull
    have hνR67M : F.M.μ ∈ R67 := F.hM.symm ▸ hνR67
    have hνMTT : F.M.μ ∈ TT.T := F.hM.symm ▸ hνT
    have hIeligible : (D.valOf I linI wfI neI hI).μ ∈ Wpull.eligible :=
      hlevIM.symm ▸ hνP
    have hI'eligible : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ ∈ Wpull.eligible :=
      hlevI'M.symm ▸ hνP
    obtain ⟨emb, hemb, htri⟩ := infra84_built_embed_aligned hWpull TT hνMTT hνMT
      I hcardIM hcardI'M F.M.X H.V (hA := hIeligible) (hA' := hI'eligible)
      (D.valOf I linI wfI neI hI).X (D.valOf I' _ wfI' ‹Nonempty I'› hI').X
      p hp hpPerm presIso.onX step.onX isoI isoI' hisoI'perm u hu huN hpk₀ hstep H.iAV H.hiAV
    obtain ⟨jAH, hjAH, hcor⟩ :=
      extendComparisonAtEqualLevel (W := W) (hν := F.M.hμ)
        (hκ := (D.valOf I' _ wfI' ‹Nonempty I'› hI').hμ) (hμ := F.hμ) hlevI'M emb hemb H.jVC
        (fun Y f hf => h67R F.M.μ F.μ hνR67M hμR67 F.M.hμ F.hμ
          (F.hM.symm ▸ F.hνμ) H.V Y F.C f H.jVC hf H.hjVC)
    obtain ⟨UH, layU, layA, hlayU, hlayA, hglue, hfree, hUH⟩ :=
      markedUpperLayout presIso step hlevI'M
    have hAmalgamation : General.AmalgamationAt W F.hμ :=
      source.source.amalgamation F.μ
        (source.source.data.hTR (hR67.1 hμR67)) F.hμ
    refine ⟨{
      V := H.V
      iAV := H.iAV
      hiAV := H.hiAV
      jVC := H.jVC
      hjVC := H.hjVC
      hV := H.hcomp
      hcover := H.hcover
      D := D
      H := I
      linH := linI
      wfH := wfI
      neH := neI
      hH := hI
      hcardH := hcardI
      presIso := presIso
      presX := presX
      presY := presY
      H' := I'
      linH' := inferInstance
      wfH' := wfI'
      neH' := ‹Nonempty I'›
      hH' := hI'
      hcardH' := hcardI'
      stripEmb := stripEmb
      stripDecomp := OrderIso.refl _
      stripEmb_decomp := fun _ => rfl
      stripFiber := stripInr I (RetFiber F.M.μ)
      stripFiber_decomp := fun _ => rfl
      step := step
      hlev' := hlevI'.trans F.hM.symm
      emb := emb
      hemb := hemb
      htri := htri
      jAH := jAH
      hjAH := hjAH
      hcor := hcor
      UH := UH
      layU := layU
      hlayU := hlayU
      layA := layA
      hlayA := hlayA
      hglue := hglue
      hfree := hfree
      hUH := hUH
    }, ?_, ?_, ?_⟩
    · rfl
    · exact infra_84_built_marg hpack hTA _ hAmalgamation
    · refine ⟨?_, ?_⟩
      · intro v x
        exact hstepX v x
      · intro v x
        exact hstepY v x

end
end AEC
