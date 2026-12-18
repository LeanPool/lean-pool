/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF

/-!
# Fixed distinguished data in the presentations (Definition 5.2(2))

REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper; definition fidelity to Definition 5.2(2)).
English, Definition 5.2(2) (aec.tex 2103): "Its elements are represented by labels applied to finite
increasing lists from I ... Fixed distinguished data are included in this request"; aec.tex 4072:
"All distinguished data here already belong to the parameter model ... adding them as constants".
Reading: the distinguished data of a presentation `F(I)` are the realizations of fixed labels on the
empty list, indexed by a type independent of `I`, each named by its own label (as constants). The
data `DistinguishedData` is not part of `WorkingScheme`, so this is a separate compatibility
structure for a presentation `N`, and `DDFixedPres` (one presentation with fixed data) is a standing
assumption of Section 8 next to `Section8Arrows` (discharged in Section 9 by `CubeScheme.IsMarked`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A label of arity `0` applied to the empty list. -/
def SupportTerm.ofArityZero {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I]
    (l : lab) (h : arity l = 0) : SupportTerm lab arity I :=
  ⟨l, fun a => (Fin.cast h a).elim0, fun a => (Fin.cast h a).elim0⟩

/-- Fixed `0`-ary labels: the label `lab0 j` at vertex `vtx j`, `j : ι`. -/
structure FixedTerms {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {F : TermTemplate K S}
    (fs : F.FiniteSupport) : Type (u + 1) where
  /-- The type indexing fixed, parameter-free terms. -/
  ι : Type u
  /-- The vertex at which a fixed term is realized. -/
  vtx : ι → S.Vertex
  /-- The nullary label realizing the fixed datum at its vertex. -/
  lab0 : ∀ j, fs.Lab (vtx j)
  arity0 : ∀ j, fs.arity (vtx j) (lab0 j) = 0

/-- The term `lab0 j` on the empty list. -/
def FixedTerms.term {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {F : TermTemplate K S}
    {fs : F.FiniteSupport} (ft : FixedTerms fs) (j : ft.ι) {I : Type u} [LinearOrder I] :
    SupportTerm (fs.Lab (ft.vtx j)) (fs.arity (ft.vtx j)) I :=
  SupportTerm.ofArityZero (ft.lab0 j) (ft.arity0 j)

theorem FixedTerms.eq_term {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S}
    {fs : F.FiniteSupport} (ft : FixedTerms fs) (j : ft.ι) {I : Type u} [LinearOrder I]
    (t : SupportTerm (fs.Lab (ft.vtx j)) (fs.arity (ft.vtx j)) I) (h : t.label = ft.lab0 j) :
    t = ft.term j :=
  SupportTerm.ext_of_label_eq h fun a => (Fin.cast ((congrArg _ h).trans (ft.arity0 j)) a).elim0

/-- **Fixed distinguished data of a presentation** (Definition 5.2(2), aec.tex 2103, 4072): the data
of every `N.pres I` are the realizations of the fixed terms `ft.term j`, `j : ft.ι` (independent of
`I`), named by injective labels. -/
def DDFixedAt {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    (DD : DistinguishedData W) {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (N : General.NaturalPresentation W fs Adm)
    (ft : FixedTerms fs) : Prop :=
  ∃ label : ft.ι → DD.Label, Function.Injective label ∧
    ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ), ∃ σ : DD.idx (N.pres hμ I hI) ≃ ft.ι, ∀ i,
        DD.lab _ i = label (σ i) ∧
        DD.dat _ i = ⟨ft.vtx (σ i), N.e hμ I hI _ (fs.realize _ (ft.term (σ i)))⟩

/-- **Standing assumption of Section 8 (Definition 5.2(2))**: the scheme has a padded natural
presentation whose distinguished data are fixed. -/
def DDFixedPres {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (DD : DistinguishedData W) : Prop :=
  ∃ (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (ft : FixedTerms fs), DDFixedAt DD N ft

/-- With no distinguished data every presentation has fixed data. -/
theorem ddFixedPres_none {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) : DDFixedPres W (DistinguishedData.none W)
      := by
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  exact ⟨fs, N, ⟨PEmpty, fun j => j.elim, fun j => j.elim, fun j => j.elim⟩,
    fun j => j.elim, fun j => j.elim, fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun i => i.elim⟩⟩

/-- Permitted arrows from two presentations into one object agree on the fixed data
(`Section8Arrows`: they preserve the data; the labels are injective). -/
theorem ddfix_agree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} {N : General.NaturalPresentation W fs Adm}
    {ft : FixedTerms fs} (h : DDFixedAt DD N ft)
    {μ μ' ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hμ' : μ' ∈ W.eligible} {hν : ν ∈ W.eligible}
    {I I' : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
    [LinearOrder I'] [Nonempty I'] [Fact (Adm I')] (hI : #I = μ) (hI' : #I' = μ')
    {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hν Y))
    (hf : W.permitted (X := N.pres hμ I hI) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ' (N.pres hμ' I' hI')) (W.asSystem hν Y))
    (hg : W.permitted (X := N.pres hμ' I' hI') (Y := Y) g) (j : ft.ι) :
    f.onVertex (ft.vtx j) (N.e hμ I hI _ (fs.realize _ (ft.term j))) =
      g.onVertex (ft.vtx j) (N.e hμ' I' hI' _ (fs.realize _ (ft.term j))) := by
  obtain ⟨label, hinj, hd⟩ := h
  obtain ⟨σ, hσ⟩ := hd hμ I hI
  obtain ⟨σ', hσ'⟩ := hd hμ' I' hI'
  obtain ⟨τ, hτ⟩ := ((harr _ _ f).1 hf).2
  obtain ⟨τ', hτ'⟩ := ((harr _ _ g).1 hg).2
  have hY : ∀ k k', DD.lab Y k = DD.lab Y k' → k = k' := by
    intro k k' hk
    have e1 := (hτ (τ.symm k)).1
    have e2 := (hτ (τ.symm k')).1
    rw [τ.apply_symm_apply, (hσ _).1] at e1 e2
    have := σ.injective (hinj (e1.symm.trans (hk.trans e2)))
    simpa using congrArg τ this
  have hk : τ (σ.symm j) = τ' (σ'.symm j) := hY _ _ (by
    rw [(hτ _).1, (hτ' _).1, (hσ _).1, (hσ' _).1, σ.apply_symm_apply, σ'.apply_symm_apply])
  have h1 := (hτ (σ.symm j)).2
  have h2 := (hτ' (σ'.symm j)).2
  rw [(hσ _).2] at h1
  rw [(hσ' _).2] at h2
  rw [hk, ← h2] at h1
  simp only [SystemArrow.mapOcc] at h1
  revert h1
  generalize hs : σ (σ.symm j) = a
  generalize hs' : σ' (σ'.symm j) = a'
  rw [σ.apply_symm_apply] at hs
  rw [σ'.apply_symm_apply] at hs'
  subst hs hs'
  intro h1
  exact eq_of_heq (Sigma.mk.inj h1).2

/-- **Fixed data read through a chart identification** (Definition 5.2(2)).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): an equivalence `σ : DD.idx X ≃ ft.ι`
with `DD.dat i = ⟨ft.vtx, e (realize (ft.term))⟩` and labels `label (σ i)` (aec.tex 2103
"Fixed distinguished data are included in this request"; aec.tex 3341 "choose a pair X = F(J)";
aec.tex 3343 "L = F(J + W)"; aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)").
The label function is a parameter so that every clause fed to one arrow reads labels through the
same function; the uses pass `hSL.choose` for `hSL : DDFixedAt DD SL.pres SL.ft` (by proof
irrelevance any proof gives the same function). -/
def DDHostClause {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (DD : DistinguishedData W)
    {fs : W.template.FiniteSupport} (ft : FixedTerms fs) (label : ft.ι → DD.Label)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ)
    {α : Type u} [LinearOrder α] [Nonempty α]
    (e : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier) : Prop :=
  ∃ σ : DD.idx X ≃ ft.ι, ∀ i,
    DD.lab X i = label (σ i) ∧
    DD.dat X i = ⟨ft.vtx (σ i),
      e (ft.vtx (σ i)) (fs.realize (ft.vtx (σ i)) (ft.term (σ i)))⟩

end
end AEC
