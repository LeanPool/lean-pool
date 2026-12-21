/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EmptiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPairScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.TermTemplate
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.SingleModelScheme
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82Steps
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83Steps
public import LeanPool.AbstractElementaryCategoricity.Section8.Theorem86Steps
public import LeanPool.AbstractElementaryCategoricity.Section7.RetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma72Mixed

/-! # Results support -/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal


/-- **The conclusion of Lemma 8.3** (restated cycle 101 to the English; stated once, used by
`lemma_8_3` and by the single-scheme tip `infra_83_lemma_8_3_full_single`). English: "There is a
fixed set-sized finitary term template F^b such that, on a further class of sufficiently closed
eligible levels, its values on well-orders are objects of C^b. Order embeddings give the
componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is
isomorphic to a value of this template of that size."
Lean: `F^b` lives on the doubled shape (base copy `inl`, extension copy `inr`, edge `inl v → inr
v`).
(1) its value on a well-order `I` of tail size *is* the marked pair `val I` (level `#I`): vertexwise
isomorphisms `eX`, `eY` of `F^b(I)` with the base and the extension that carry the edge of `F^b(I)`
to the pair's inclusion and the specified maps of each copy to those of `X`, `Y` (the mark is the
pair's mark); (2) every order embedding `f : I ↪o J` (also between levels) gives a marked arrow
`val I → val J` (carrying the mark to the mark) which is `F^b(f)` under `eX`, `eY`; (3) every marked
pair at a tail level is isomorphic as a marked pair (vertexwise bijective marked arrow) to the value
of its size. (Cycle 95–100 form, `infra_83_lemma_8_3_weak_single`, only asked for unrelated
per-vertex isomorphisms in (1) and arbitrary marked arrows in (2); audit
`infra_83_template_presents_pair`.) -/
def Lemma83Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T,
    ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P,
    ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
    ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
      -- (1) the values are the marked pairs (edge and specified maps carried over)
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
        (val I hI).μ = #I ∧
        (∀ v x, (val I hI).incl.onVertex v (eX I hI v x) =
          eY I hI v ((F.present I).edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).X).edge h (eX I hI i x) =
            eX I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).Y).edge h (eY I hI i x) =
            eY I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))) ∧
      -- (2) order embeddings give marked arrows, equal to `F^b(f)` under the presentations
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
          (hI : #I ∈ T) (hJ : #J ∈ T),
        ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
          (∀ v x, arr.onX.onVertex v (eX I hI v x) =
            eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
          (∀ v x, arr.onY.onVertex v (eY I hI v x) =
            eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x))) ∧
      -- (3) every marked pair at a tail level is isomorphic, as a marked pair, to a value
      (∀ M : MarkedPair K S W P, M.μ ∈ T →
        ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
          (hI : #I ∈ T), #I = M.μ ∧
          ∃ arr : MarkedArrow K S W P M (val I hI),
            (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
            ∀ v, Function.Bijective (arr.onY.onVertex v))


/-- Two-part testing on a specified class of levels. -/
def Lemma84TestingOn {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {T : Set Cardinal.{u}} (hT : Tail W.eligible T) : Prop :=
    ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
      ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
        ∀ μ (hμ : μ ∈ T), ν < μ →
        ∀ (M M' : MarkedPair K S W P), M.μ = ν → M'.μ = ν →
        ∀ (iso : MarkedArrow K S W P M M'),
          (∀ v, Function.Bijective (iso.onX.onVertex v)) →
          (∀ v, Function.Bijective (iso.onY.onVertex v)) →
        ∀ (C Tt Tt' : W.Object μ (Tail.mem hT hμ))
          (aC : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem _ C))
          (aC' : SystemArrow K S (W.asSystem M'.hμ M'.X) (W.asSystem _ C))
          (cT : SystemArrow K S (W.asSystem _ C) (W.asSystem _ Tt))
          (cT' : SystemArrow K S (W.asSystem _ C) (W.asSystem _ Tt'))
          (uT : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem _ Tt))
          (uT' : SystemArrow K S (W.asSystem M'.hμ M'.Y) (W.asSystem _ Tt')),
          W.permitted (X := M.X) (Y := C) aC → W.permitted (X := M'.X) (Y := C) aC' →
          ∀ (hcT : W.permitted (X := C) (Y := Tt) cT) (hcT' : W.permitted (X := C) (Y := Tt') cT'),
          W.permitted (X := M.Y) (Y := Tt) uT → W.permitted (X := M'.Y) (Y := Tt') uT' →
          SystemArrow.comp iso.onX aC' = aC →
          SystemArrow.comp M.incl uT = SystemArrow.comp aC cT →
          SystemArrow.comp M'.incl uT' = SystemArrow.comp aC' cT' →
          -- `b/C` and `b′/C` are the prescribed free extensions
          (∃ e, SameGaloisType
            (⟨μ, Tail.mem hT hμ, Tt, cT, hcT, M.bIdx, fun j => uT.mapOcc (M.b j)⟩ :
              TupleOver K S W (Tail.mem hT hμ) C)
            (P.assign (Tail.mem hT hμ) C) e (Equiv.refl _)) →
          (∃ e, SameGaloisType
            (⟨μ, Tail.mem hT hμ, Tt', cT', hcT', M.bIdx,
              fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j))⟩ : TupleOver K S W (Tail.mem hT hμ) C)
            (P.assign (Tail.mem hT hμ) C) e (Equiv.refl _)) →
          -- corresponding bounded tuples of `U`, `U′`, with the marks, have equal types over `C`
          (∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < ν →
            SameGaloisType
              (⟨μ, Tail.mem hT hμ, Tt, cT, hcT, ι ⊕ M.bIdx,
                Sum.elim (fun i => uT.mapOcc (t i)) (fun j => uT.mapOcc (M.b j))⟩ :
                TupleOver K S W (Tail.mem hT hμ) C)
              (⟨μ, Tail.mem hT hμ, Tt', cT', hcT', ι ⊕ M.bIdx,
                Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (t i)))
                  (fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j)))⟩ :
                TupleOver K S W (Tail.mem hT hμ) C)
              (Equiv.refl _) (Equiv.refl _)) →
          ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem _ Tt))
            (v' : α → Occurrence K S (W.asSystem _ Tt')), #α ≤ σ →
            (∀ {ιU ιC : Type u} (ZU : ιU → Occurrence K S (W.asSystem M.hμ M.Y))
                (ZC : ιC → Occurrence K S (W.asSystem _ C)), #ιU + #ιC ≤ k ν σ →
              W.DiagramEq (X := Tt) (Y := Tt')
                (Sum.elim v (Sum.elim (fun i => uT.mapOcc (ZU i)) (fun i => cT.mapOcc (ZC i))))
                (Sum.elim v' (Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (ZU i)))
                  (fun i => cT'.mapOcc (ZC i))))) →
            ∀ {ιU ιC : Type u} (ZU : ιU → Occurrence K S (W.asSystem M.hμ M.Y))
                (ZC : ιC → Occurrence K S (W.asSystem _ C)), #ιU + #ιC < ν →
              W.DiagramEq (X := Tt) (Y := Tt')
                (Sum.elim v (Sum.elim (fun i => uT.mapOcc (ZU i)) (fun i => cT.mapOcc (ZC i))))
                (Sum.elim v' (Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (ZU i)))
                  (fun i => cT'.mapOcc (ZC i))))

/-- The full conclusion of **Lemma 8.4**. For the single-model scheme the remaining
designated-witness requirement is characterized by `lemma84Conclusion_iff_thin_witness`. -/
def Lemma84Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ T, ∃ hT : Tail W.eligible T, Lemma84TestingOn W P hT

/-- **Lemma 8.5** (Chain closure). English: "At further sufficiently closed levels, C^b has unions
of increasing chains of total size equal to the level. The union is a marked pair. The
common-upper-bound clause holds as well, including into an eligible larger level." This is
Definition 5.2(1) (`HasChainUnions`) for marked pairs and marked arrows, clause by clause: the chain
is indexed by a nonempty linear order of marked pairs at the level `μ`, with marked arrows `le i j`
for `i ≤ j` that are the identity at `i = i` and compose on both components; its union has total
size `μ` (at each vertex of `X` and of `Y` a set of at most `μ` members represents every element up
to the chain identifications); the union `U` is a marked pair at the level `μ` with a cocone of
marked arrows that jointly covers both components (it is the union, not a larger pair); and every
cocone of marked arrows into a marked pair at an eligible level `≥ μ` factors through `U` by a
marked arrow. Hypotheses: the Section 8 conventions. -/
def Lemma85Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ T, ∃ _hT : Tail W.eligible T,
    ∀ μ, μ ∈ T → ∀ (index : Type u) [LinearOrder index] [Nonempty index]
      (M : index → MarkedPair K S W P),
      (∀ i, (M i).μ = μ) →
      ∀ (le : ∀ i j, i ≤ j → MarkedArrow K S W P (M i) (M j)),
      (∀ i, (le i i le_rfl).onX = SystemArrow.refl _ ∧ (le i i le_rfl).onY = SystemArrow.refl _) →
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
        SystemArrow.comp (le i j hij).onX (le j k hjk).onX = (le i k (hij.trans hjk)).onX ∧
        SystemArrow.comp (le i j hij).onY (le j k hjk).onY = (le i k (hij.trans hjk)).onY) →
      (∀ v, ∃ A : Set (Σ i, ((W.asSystem (M i).hμ (M i).X).obj v).carrier), #A ≤ μ ∧
        ∀ i (x : ((W.asSystem (M i).hμ (M i).X).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : index) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onX.onVertex v x = (le p.1 k hpk).onX.onVertex v p.2) →
      (∀ v, ∃ A : Set (Σ i, ((W.asSystem (M i).hμ (M i).Y).obj v).carrier), #A ≤ μ ∧
        ∀ i (x : ((W.asSystem (M i).hμ (M i).Y).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : index) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onY.onVertex v x = (le p.1 k hpk).onY.onVertex v p.2) →
      ∃ U : MarkedPair K S W P, U.μ = μ ∧
        ∃ incl : ∀ i, MarkedArrow K S W P (M i) U,
          (∀ i j (hij : i ≤ j),
            SystemArrow.comp (le i j hij).onX (incl j).onX = (incl i).onX ∧
            SystemArrow.comp (le i j hij).onY (incl j).onY = (incl i).onY) ∧
          (∀ v (x : ((W.asSystem U.hμ U.X).obj v).carrier),
            ∃ i y, (incl i).onX.onVertex v y = x) ∧
          (∀ v (x : ((W.asSystem U.hμ U.Y).obj v).carrier),
            ∃ i y, (incl i).onY.onVertex v y = x) ∧
          ∀ (Z : MarkedPair K S W P), Z.μ ∈ W.eligible → μ ≤ Z.μ →
            ∀ (toZ : ∀ i, MarkedArrow K S W P (M i) Z),
            (∀ i j (hij : i ≤ j),
              SystemArrow.comp (le i j hij).onX (toZ j).onX = (toZ i).onX ∧
              SystemArrow.comp (le i j hij).onY (toZ j).onY = (toZ i).onY) →
            ∃ toU : MarkedArrow K S W P U Z, ∀ i,
              SystemArrow.comp (incl i).onX toU.onX = (toZ i).onX ∧
              SystemArrow.comp (incl i).onY toU.onY = (toZ i).onY

/-- **Theorem 8.6** conclusion (named so assemble can target it): the marked scheme `C^b` of
Definition 8.1, presented by marked pairs, is a working package on a further eligible subclass,
with arrows the componentwise strong embeddings preserving its distinguished data. -/
def Theorem86Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (D : DistinguishedData W) (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) : Prop :=
  ∃ W' : MarkedPairScheme W P,
    IsWorkingPackage W'.scheme ∧ EligibleSubclass R W'.scheme.eligible ∧
    Section8Arrows W'.scheme (W'.data D) ∧
    (∀ μ (hμ : μ ∈ W'.scheme.eligible), Nonempty (W'.scheme.Object μ hμ)) ∧
    (∀ μ (hμ : μ ∈ W'.scheme.eligible) (X' : W'.scheme.Object μ hμ),
      ∃ M : MarkedPair K S W P, M.μ = μ ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.scheme.eligible,
      ∃ X' : W'.scheme.Object M.μ hμ',
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ μ ν (hμ : μ ∈ W'.scheme.eligible) (hν : ν ∈ W'.scheme.eligible)
      (X' : W'.scheme.Object μ hμ) (Y' : W'.scheme.Object ν hν)
      (f : SystemArrow K S.doubled (W'.scheme.asSystem hμ X') (W'.scheme.asSystem hν Y')),
      W'.scheme.permitted (X := X') (Y := Y') f →
      ∃ (M N : MarkedPair K S W P) (_arr : MarkedArrow K S W P M N),
        M.μ = μ ∧ N.μ = ν ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.Y).obj v).carrier)))

end
end AEC
