/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sDiagonal
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
One questioned comparison of Lemma 8.4 (aec.tex 3409–3416), and the objects the proof
builds for it: `V ≤ C`, the strip `A_{H'}`, the embedding `V → A_{H'}` over `A`, the
Corollary 6.7 arrow `A_{H'} → C` over `V`, and layout (8) `U_H ∪ A_{H'}` inside `U_{H'}`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- interpretation (aec.tex 3401, 3417). A tail inside an eligible class on which Lemma 7.2
applies at every infinite `σ` below the level, for tuples of size `< ν` in the mixed clause,
the universal-strip testing tail contains the class, and Corollary 6.7 applies between its
levels. The strip tail's testing function closes `ν` under `g(max(σ, ℵ₀))`.
REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "Lemma 7.2 determines its joint type";
aec.tex 2710 "There is a specified actual type p_B over B, called its free lift").
`unique` is that specification: two tied-free lifts along one arrow are one Galois type. -/
structure Infra84Ready {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T5 T : Set Cardinal.{u}) : Prop where
  same : ∀ μ, μ ∈ T → ∀ σ, ℵ₀ ≤ σ → σ < μ → Lemma72SameLevel W σ μ
  mixed : ∀ ν μ, ν ∈ T → μ ∈ T → ν ≤ μ →
    ∀ σ, ℵ₀ ≤ σ → Lemma72Mixed W σ ν μ
  hembed : ∃ TT : Infra72TestingTail W T5, T ⊆ TT.T
  h67 : ∀ {ν μ : Cardinal.{u}}, ν ∈ T → μ ∈ T →
    ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
    ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
      (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
      W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
      ∃ gArrow : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
        W.permitted (X := B) (Y := N) gArrow ∧ SystemArrow.comp f gArrow = i
  /-- Theorem 6.10, the uniqueness half, on this class (aec.tex 2710). -/
  unique : ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
    ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
      (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
      (_hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A)
      (qB qB' : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx) (eB' : p.idx ≃ qB'.idx),
      p.ν = ν → #p.idx < ν → qB.ν = μ → qB'.ν = μ →
      General.IsTiedFreeMixed f p qB eB → General.IsTiedFreeMixed f p qB' eB' →
      SameGaloisType qB qB' eB.symm eB'.symm

/-- Restrict the readiness clauses to a smaller eligible class. This lets a caller combine
the layout-construction tail with an independently chosen testing tail without losing the
frame-specific uniqueness and embedding hypotheses. -/
theorem Infra84Ready.restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {T5 T T' : Set Cardinal.{u}}
    (ready : Infra84Ready W T5 T) (hT' : T' ⊆ T) :
    Infra84Ready W T5 T' where
  same := fun μ hμ σ hσ hσμ => ready.same μ (hT' hμ) σ hσ hσμ
  mixed := fun ν μ hν hμ hνμ σ hσ =>
    ready.mixed ν μ (hT' hν) (hT' hμ) hνμ σ hσ
  hembed := by
    obtain ⟨TT, hTT⟩ := ready.hembed
    exact ⟨TT, fun μ hμ => hTT (hT' hμ)⟩
  h67 := fun hνT hμT hν hμ hνμ A B N f i hf hi =>
    ready.h67 (hT' hνT) (hT' hμT) hν hμ hνμ A B N f i hf hi
  unique := fun ν μ hνT hμT hν hμ hνμ A B f hf p qB qB' eB eB' hp hidx
    hq hq' hTF hTF' =>
    ready.unique ν μ (hT' hνT) (hT' hμT) hν hμ hνμ f hf p qB qB' eB eB'
      hp hidx hq hq' hTF hTF'

/-- The data of one Lemma 8.4 comparison, before the layout is built.

Levels `ν < μ`. `M.X` and `M.Y` are `A` and `U` at level `ν`; `C`, `Tt`, `Tt'` are at
level `μ`. `(A, U, b)` sits in `Tt` and its specified image `(A, U', b')` sits in `Tt'`.
`iso` is `U ≃ U'` and fixes `A`. `hb` and `hb'` are the prescribed free extensions over
`C`. `htypes` is equal types over `C` of corresponding bounded tuples of `U` and `U'`,
jointly with the marks. `ZU`, `ZC` is the one questioned joint test from `U` and `C`. -/
structure Infra84Frame {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  /-- The size bound used for the queries on the marked pairs. -/
  ν : Cardinal.{u}
  /-- The common eligible level of the comparison objects. -/
  μ : Cardinal.{u}
  hν : ν ∈ W.eligible
  hμ : μ ∈ W.eligible
  hνμ : ν < μ
  /-- The first marked pair compared by the frame. -/
  M : MarkedPair K S W P
  /-- The second marked pair compared by the frame. -/
  M' : MarkedPair K S W P
  hM : M.μ = ν
  hM' : M'.μ = ν
  /-- The marked comparison arrow between the two pairs. -/
  iso : MarkedArrow K S W P M M'
  isoX : ∀ v, Function.Bijective (iso.onX.onVertex v)
  isoY : ∀ v, Function.Bijective (iso.onY.onVertex v)
  /-- The comparison base in which the two smaller bases are embedded. -/
  C : W.Object μ hμ
  /-- The target system used for testing the first marked pair. -/
  Tt : W.Object μ hμ
  /-- The target system used for testing the second marked pair. -/
  Tt' : W.Object μ hμ
  /-- The embedding of the first base into the comparison base. -/
  aC : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem hμ C)
  /-- The embedding of the second base into the comparison base. -/
  aC' : SystemArrow K S (W.asSystem M'.hμ M'.X) (W.asSystem hμ C)
  /-- The embedding of the comparison base into the first test target. -/
  cT : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ Tt)
  /-- The embedding of the comparison base into the second test target. -/
  cT' : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ Tt')
  /-- The arrow from the first upper object to its test target. -/
  uT : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem hμ Tt)
  /-- The arrow from the second upper object to its test target. -/
  uT' : SystemArrow K S (W.asSystem M'.hμ M'.Y) (W.asSystem hμ Tt')
  haC : W.permitted (X := M.X) (Y := C) aC
  haC' : W.permitted (X := M'.X) (Y := C) aC'
  hcT : W.permitted (X := C) (Y := Tt) cT
  hcT' : W.permitted (X := C) (Y := Tt') cT'
  huT : W.permitted (X := M.Y) (Y := Tt) uT
  huT' : W.permitted (X := M'.Y) (Y := Tt') uT'
  hfix : SystemArrow.comp iso.onX aC' = aC
  hsq : SystemArrow.comp M.incl uT = SystemArrow.comp aC cT
  hsq' : SystemArrow.comp M'.incl uT' = SystemArrow.comp aC' cT'
  hb : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt, cT, hcT, M.bIdx, fun j => uT.mapOcc (M.b j)⟩ : TupleOver K S W hμ C)
    (P.assign hμ C) e (Equiv.refl _)
  hb' : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt', cT', hcT', M.bIdx, fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j))⟩ :
      TupleOver K S W hμ C)
    (P.assign hμ C) e (Equiv.refl _)
  htypes : ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < ν →
    SameGaloisType
      (⟨μ, hμ, Tt, cT, hcT, ι ⊕ M.bIdx,
        Sum.elim (fun i => uT.mapOcc (t i)) (fun j => uT.mapOcc (M.b j))⟩ :
        TupleOver K S W hμ C)
      (⟨μ, hμ, Tt', cT', hcT', ι ⊕ M.bIdx,
        Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (t i)))
          (fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j)))⟩ :
        TupleOver K S W hμ C)
      (Equiv.refl _) (Equiv.refl _)
  /-- The index type of the query in the upper object of the first pair. -/
  questU : Type u
  /-- The index type of the query in the common comparison base. -/
  questC : Type u
  /-- The occurrences making up the upper-object query. -/
  ZU : questU → Occurrence K S (W.asSystem M.hμ M.Y)
  /-- The occurrences making up the comparison-base query. -/
  ZC : questC → Occurrence K S (W.asSystem hμ C)
  hquest : #questU + #questC < ν
  /-- interpretation (aec.tex 3401, 3420): `ν` and `μ` lie on the chained tail. -/
  T : Set Cardinal.{u}
  hνT : ν ∈ T
  hμT : μ ∈ T
  ready : Infra84Ready W W.eligible T

/-- The joint list of a candidate `v` with a test from `U` and `C`, read in `T`. -/
abbrev Infra84Frame.candT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {α ιU ιC : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (ZU : ιU → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (ZC : ιC → Occurrence K S (W.asSystem F.hμ F.C)) :
    α ⊕ (ιU ⊕ ιC) → Occurrence K S (W.asSystem F.hμ F.Tt) :=
  Sum.elim v (Sum.elim (fun i => F.uT.mapOcc (ZU i)) (fun i => F.cT.mapOcc (ZC i)))

/-- The same joint, read in `T'` through the specified map `U ≃ U'`. -/
abbrev Infra84Frame.candT' {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {α ιU ιC : Type u} (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt'))
    (ZU : ιU → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (ZC : ιC → Occurrence K S (W.asSystem F.hμ F.C)) :
    α ⊕ (ιU ⊕ ιC) → Occurrence K S (W.asSystem F.hμ F.Tt') :=
  Sum.elim v' (Sum.elim (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (ZU i)))
    (fun i => F.cT'.mapOcc (ZC i)))

/-- Lemma 8.3's data, unpacked so a later step can name the template values `val I`
(aec.tex 3407 "Present (A, U, b) as F^b(H)"). -/
structure Lemma83Data {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  /-- The order-indexed template presenting pairs of marked systems. -/
  template : TermTemplate K S.doubled
  /-- The eligible tail on which the marked-pair template realizes its data. -/
  T : Set Cardinal.{u}
  hT : Tail W.eligible T
  /-- The marked pair realized by the template at a chosen presenting order. -/
  val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
    #I ∈ T → MarkedPair K S W P
  /-- The vertexwise identification from the base side of the template to the realized pair. -/
  eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
    (hI : #I ∈ T) → ∀ v, ((template.present I).obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier
  /-- The vertexwise identification from the upper side of the template to the realized pair. -/
  eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
    (hI : #I ∈ T) → ∀ v, ((template.present I).obj (Sum.inr v)).carrier ≃[K.τ]
      ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier
  values : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (val I hI).μ = #I ∧
    (∀ v x, (val I hI).incl.onVertex v (eX I hI v x) =
      eY I hI v ((template.present I).edge
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (val I hI).hμ (val I hI).X).edge h (eX I hI i x) =
        eX I hI j ((template.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (val I hI).hμ (val I hI).Y).edge h (eY I hI i x) =
        eY I hI j ((template.present I).edge
          (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))
  arrows : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T),
    ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
      (∀ v x, arr.onX.onVertex v (eX I hI v x) =
        eX J hJ v ((template.onOrder f).onVertex (Sum.inl v) x)) ∧
      (∀ v x, arr.onY.onVertex v (eY I hI v x) =
        eY J hJ v ((template.onOrder f).onVertex (Sum.inr v) x))
  present : ∀ M : MarkedPair K S W P, M.μ ∈ T →
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
      (hI : #I ∈ T), #I = M.μ ∧
      ∃ arr : MarkedArrow K S W P M (val I hI),
        (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
        ∀ v, Function.Bijective (arr.onY.onVertex v)

theorem Lemma83Data.of {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (h : Lemma83Conclusion W P) : Nonempty (Lemma83Data W P) := by
  obtain ⟨template, T, hT, val, eX, eY, hvalues, harrows, hpresent⟩ := h
  exact ⟨⟨template, T, hT, val, eX, eY, hvalues, harrows, hpresent⟩⟩

/-- `D.val` with the order instances supplied as arguments, so a later structure can name
the value without those instances being in scope. -/
def Lemma83Data.valOf {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (D : Lemma83Data W P)
    (I : Type u) (lin : LinearOrder I) (wf : WellFoundedLT I) (ne : Nonempty I)
    (hI : #I ∈ D.T) : MarkedPair K S W P :=
  @Lemma83Data.val K S W P D I lin wf ne hI

/-- Objects built for the questioned test (aec.tex 3407–3411). `V` contains the `C`-part
over `A`. `AH` is `A_{H'}`. `emb` is `V → A_{H'}` over `A`, and `jAH` is Corollary 6.7's
`A_{H'} → C` over `V`. `UH` is `U_{H'}`, with layout (8) the two arrows `layU`, `layA`
glued over `A`. `hfree` is "the marginal of `b` over `A_{H'}` is the prescribed free
extension." -/
structure Infra84Built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P) where
  /-- The chosen intermediate object between the first base and the comparison base. -/
  V : W.Object F.M.μ F.M.hμ
  /-- The inclusion of the first base into the intermediate object. -/
  iAV : SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem F.M.hμ V)
  hiAV : W.permitted (X := F.M.X) (Y := V) iAV
  /-- The inclusion of the intermediate object into the comparison base. -/
  jVC : SystemArrow K S (W.asSystem F.M.hμ V) (W.asSystem F.hμ F.C)
  hjVC : W.permitted (X := V) (Y := F.C) jVC
  hV : SystemArrow.comp iAV jVC = F.aC
  hcover : ∀ a, ∃ y : Occurrence K S (W.asSystem F.M.hμ V), F.ZC a = jVC.mapOcc y
  /-- Lemma 8.3's data. `H` presents `(A, U, b)` and `H'` is `H` with the universal strip. -/
  D : Lemma83Data W P
  /-- The index order used to arrange the comparison layout. -/
  H : Type u
  /-- The linear order structure used on the comparison layout. -/
  linH : LinearOrder H
  wfH : WellFoundedLT H
  neH : Nonempty H
  hH : #H ∈ D.T
  hcardH : #H = F.ν
  /-- aec.tex 3407: present `(A, U, b)` as `F^b(H)`. The marked arrow is vertexwise bijective and
  carries the mark (`MarkedArrow.preserves_mark`). -/
  presIso : MarkedArrow K S W P F.M (D.valOf H linH wfH neH hH)
  presX : ∀ v, Function.Bijective (presIso.onX.onVertex v)
  presY : ∀ v, Function.Bijective (presIso.onY.onVertex v)
  /-- The presentation order after adjoining the universal strip. -/
  H' : Type u
  /-- The linear order of the extended presentation. -/
  linH' : LinearOrder H'
  wfH' : WellFoundedLT H'
  neH' : Nonempty H'
  hH' : #H' ∈ D.T
  hcardH' : #H' = F.ν
  /-- `H ↪o H'`, the universal strip appended to `H`. -/
  stripEmb : @OrderEmbedding H H' linH.toLE linH'.toLE
  /-- The strip construction retains its two actual order segments. -/
  stripDecomp : H' ≃o stripAppend H (RetFiber F.M.μ)
  stripEmb_decomp : ∀ i, stripDecomp (stripEmb i) = stripInl H (RetFiber F.M.μ) i
  /-- Embed an individual retraction fiber in the enlarged order. -/
  stripFiber : @OrderEmbedding (RetFiber F.M.μ) H'
    (inferInstance : LE (RetFiber F.M.μ)) linH'.toLE
  stripFiber_decomp : ∀ j, stripDecomp (stripFiber j) = stripInr H (RetFiber F.M.μ) j
  /-- The template arrow `F^b(H) → F^b(H')` (aec.tex 3369, mixed sizes). `aAH` is
  `presIso.onX ≫ step.onX` (REPAIR OF STUB DECOMPOSITION, aec.tex 3407). -/
  step : MarkedArrow K S W P
    (D.valOf H linH wfH neH hH) (D.valOf H' linH' wfH' neH' hH')
  /-- `(D.val H').μ = ν = M.μ`, so the value's objects live at the level of `A`. -/
  hlev' : (D.valOf H' linH' wfH' neH' hH').μ = F.M.μ
  /-- The arrow placing the intermediate object in the layout. -/
  emb : SystemArrow K S (W.asSystem F.M.hμ V)
    (W.asSystem (D.valOf H' linH' wfH' neH' hH').hμ (D.valOf H' linH' wfH' neH' hH').X)
  hemb : W.permitted (X := V) (Y := (D.valOf H' linH' wfH' neH' hH').X) emb
  /-- `V → A_{H'}` over `A`: the composite is the template arrow precomposed with the
  presentation of `A`. -/
  htri : SystemArrow.comp iAV emb = SystemArrow.comp presIso.onX step.onX
  /-- The arrow comparing the layout's base with the appropriate comparison system. -/
  jAH : SystemArrow K S
    (W.asSystem (D.valOf H' linH' wfH' neH' hH').hμ (D.valOf H' linH' wfH' neH' hH').X)
    (W.asSystem F.hμ F.C)
  hjAH : W.permitted (X := (D.valOf H' linH' wfH' neH' hH').X) (Y := F.C) jAH
  hcor : SystemArrow.comp emb jAH = jVC
  /-- The upper object of the laid-out marked pair. -/
  UH : W.Object F.M.μ F.M.hμ
  /-- Embed the first upper object into the upper layout object. -/
  layU : SystemArrow K S (W.asSystem F.M.hμ F.M.Y) (W.asSystem F.M.hμ UH)
  hlayU : W.permitted (X := F.M.Y) (Y := UH) layU
  /-- Embed the first base object into the base layout object. -/
  layA : SystemArrow K S
    (W.asSystem (D.valOf H' linH' wfH' neH' hH').hμ (D.valOf H' linH' wfH' neH' hH').X)
    (W.asSystem F.M.hμ UH)
  hlayA : W.permitted (X := (D.valOf H' linH' wfH' neH' hH').X) (Y := UH) layA
  hglue : SystemArrow.comp F.M.incl layU =
    SystemArrow.comp (SystemArrow.comp presIso.onX step.onX) layA
  hfree : ∃ e1 : F.M.bIdx ≃
      (P.assign (D.valOf H' linH' wfH' neH' hH').hμ (D.valOf H' linH' wfH' neH' hH').X).idx,
    SameGaloisType
      (⟨F.M.μ, F.M.hμ, UH, layA, hlayA, F.M.bIdx, fun j => layU.mapOcc (F.M.b j)⟩ :
        TupleOver K S W (D.valOf H' linH' wfH' neH' hH').hμ
          (D.valOf H' linH' wfH' neH' hH').X)
      (P.assign (D.valOf H' linH' wfH' neH' hH').hμ (D.valOf H' linH' wfH' neH' hH').X)
      e1 (Equiv.refl _)
  /-- `U_{H'}` is the extension of the Lemma 8.3 value at `H'`. -/
  hUH : HEq UH (D.valOf H' linH' wfH' neH' hH').Y

/-- The strip arrow acts on the two template charts by the corresponding order embedding. -/
def Infra84Built.HasTemplateStep {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : Prop := by
  letI : LinearOrder B.H := B.linH
  letI : WellFoundedLT B.H := B.wfH
  letI : Nonempty B.H := B.neH
  letI : LinearOrder B.H' := B.linH'
  letI : WellFoundedLT B.H' := B.wfH'
  letI : Nonempty B.H' := B.neH'
  exact
    (∀ v x, B.step.onX.onVertex v (B.D.eX B.H B.hH v x) =
      B.D.eX B.H' B.hH' v
        ((B.D.template.onOrder B.stripEmb).onVertex (Sum.inl v) x)) ∧
    (∀ v x, B.step.onY.onVertex v (B.D.eY B.H B.hH v x) =
      B.D.eY B.H' B.hH' v
        ((B.D.template.onOrder B.stripEmb).onVertex (Sum.inr v) x))

/-- `A_{H'}` is the base of `D.val H'` (aec.tex 3407). REPAIR OF STUB DECOMPOSITION:
this is the value, not a field identified with it by `HEq`. -/
def Infra84Built.base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : MarkedPair K S W P :=
  B.D.valOf B.H' B.linH' B.wfH' B.neH' B.hH'

/-- `A_{H'} = (D.val H').X`. -/
def Infra84Built.AH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : W.Object B.base.μ B.base.hμ :=
  B.base.X

/-- `A → A_{H'}` is the template arrow of the strip, precomposed with the presentation
of `A` (aec.tex 3407, the arrow clause of Lemma 8.3). -/
def Infra84Built.aAH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem B.base.hμ B.AH) :=
  SystemArrow.comp B.presIso.onX B.step.onX

theorem Infra84Built.haAH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    W.permitted (X := F.M.X) (Y := B.AH) B.aAH :=
  W.comp B.presIso.onX B.step.onX B.presIso.onX_arrow B.step.onX_arrow

/-- `(u, b)` with a tuple `z` of `A_{H'}`, read in `T` over `A_{H'}`. -/
def Infra84Built.jointT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    TupleOver K S W B.base.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt, SystemArrow.comp B.jAH F.cT, W.comp B.jAH F.cT B.hjAH F.hcT,
    (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => F.uT.mapOcc (u i)) (fun j => F.uT.mapOcc (F.M.b j)))
      (fun k => F.cT.mapOcc (B.jAH.mapOcc (z k)))⟩

/-- The same joint, read in `T'` through `U ≃ U'`. -/
def Infra84Built.jointT' {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    TupleOver K S W B.base.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt', SystemArrow.comp B.jAH F.cT', W.comp B.jAH F.cT' B.hjAH F.hcT',
    (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))
        (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))))
      (fun k => F.cT'.mapOcc (B.jAH.mapOcc (z k)))⟩

/-- The mark `b` read in `T` over `A_{H'}`. -/
def Infra84Built.markT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : TupleOver K S W B.base.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt, SystemArrow.comp B.jAH F.cT, W.comp B.jAH F.cT B.hjAH F.hcT,
    F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩

/-- The mark `b'` read in `T'` over `A_{H'}`, through `U ≃ U'`. -/
def Infra84Built.markT' {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : TupleOver K S W B.base.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt', SystemArrow.comp B.jAH F.cT', W.comp B.jAH F.cT' B.hjAH F.hcT',
    F.M.bIdx, fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))⟩


/-- The `T` and `T'` readings of "the marginal of `b` over `A_{H'}` is the prescribed type."
The layout reading is `Infra84Built.hfree`. -/
def Infra84Marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) : Prop :=
  (∃ e1 : F.M.bIdx ≃ (P.assign B.base.hμ B.AH).idx,
      SameGaloisType B.markT (P.assign B.base.hμ B.AH) e1 (Equiv.refl _)) ∧
    ∃ e1 : F.M.bIdx ≃ (P.assign B.base.hμ B.AH).idx,
      SameGaloisType B.markT' (P.assign B.base.hμ B.AH) e1 (Equiv.refl _)

/-- `V ≤ C` at the level of `A`, containing `A` and the questioned tuple from `C`
(aec.tex 3407). -/
structure Infra84Hull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P) where
  /-- The small intermediate hull chosen for the marked-pair comparison. -/
  V : W.Object F.M.μ F.M.hμ
  /-- The arrow from the first base to the intermediate hull. -/
  iAV : SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem F.M.hμ V)
  hiAV : W.permitted (X := F.M.X) (Y := V) iAV
  /-- The arrow from the intermediate hull to the common comparison base. -/
  jVC : SystemArrow K S (W.asSystem F.M.hμ V) (W.asSystem F.hμ F.C)
  hjVC : W.permitted (X := V) (Y := F.C) jVC
  hcomp : SystemArrow.comp iAV jVC = F.aC
  hcover : ∀ a, ∃ y : Occurrence K S (W.asSystem F.M.hμ V), F.ZC a = jVC.mapOcc y

/-- The same joint, read in layout (8) inside `U_{H'}`. The list is one concatenation, so
an overlap of the `U`-part with the `A_{H'}`-part is part of the type. -/
def Infra84Built.jointUH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    TupleOver K S W B.base.hμ B.AH :=
  ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => B.layU.mapOcc (u i)) (fun j => B.layU.mapOcc (F.M.b j)))
      (fun k => B.layA.mapOcc (z k))⟩

end
end AEC
