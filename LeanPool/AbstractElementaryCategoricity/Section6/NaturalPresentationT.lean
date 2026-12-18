/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedPresentation

/-!
- result: Lemma 8.4, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:748-768
- step: a presentation of an arbitrary term template, with the strip's composition law.
-/

@[expose] public section

/-!
A copy of `NaturalPresentation` whose template is an argument, not `W.template`.
The proved development in `General615.lean` is unchanged. `infra_615T_pushOcc_comp` is the rewrite
at
`General615.lean:1546`, and `infra_615T_scheme_arrow_glue` is the theorem whose proof
rewrites at `:2886` and `:3036`. Each `W.template.onOrder_comp` becomes `Tm.onOrder_comp`
(`TermTemplate.onOrder_comp`, `AEC/Section5/TermTemplate.lean:81-85`).
-/

namespace AEC.General

noncomputable section

open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}


/-- `NaturalPresentation` for a term template `Tm`. Paper, Proposition 6.15 (aec.tex 2761):
one presentation `G` at every eligible level. Here `G` is `Tm`, not `W.template`. -/
structure NaturalPresentationT (W : WorkingScheme K S) (Tm : TermTemplate K S)
    (fs : Tm.FiniteSupport) (Adm : ∀ (J : Type u) [LinearOrder J], Prop) where
  adm_mono : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J], Adm I → (I ↪o J) → #J = #I → Adm J
  adm_padded : ∀ (J : Type u) [LinearOrder J], IsPadded J → Adm J
  /-- The scheme object obtained by presenting an order with the selected template. -/
  pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)], #I = μ → W.Object μ hμ
  /-- The vertexwise isomorphisms identifying the chosen template with the presented system. -/
  e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) (v : S.Vertex),
    ((Tm.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres hμ I hI)).obj v).carrier
  e_edge : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((Tm.present I).obj i).carrier),
    (W.asSystem hμ (pres hμ I hI)).edge h (e hμ I hI i x) =
      e hμ I hI j ((Tm.present I).edge h x)
  arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [Fact (Adm I)] [Fact (Adm J)] (f : I ↪o J) (hI : #I = μ) (hJ : #J = ν),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres hμ I hI)) (W.asSystem hν (pres hν J hJ)),
      W.permitted (X := pres hμ I hI) (Y := pres hν J hJ) arr ∧
      ∀ v x, arr.onVertex v (e hμ I hI v x) = e hν J hJ v ((Tm.onOrder f).onVertex v x)
  natural : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    [Fact (Adm J)] [Fact (Adm J')] (hJ : #J = μ) (hJ' : #J' = ν) {α : Type u} (_hαμ : #α < μ)
    (_hαν : #α < ν) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres hμ J hJ) (Y := pres hν J' hJ')
      (fun i => ⟨v i, e hμ J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e hν J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)


/-- View an arbitrary-template presentation as a scheme whose fixed template is `Tm`.
The package core is unchanged by `WorkingScheme.withTemplate`; the presentation clause itself is
provided separately by `N`. -/
def NaturalPresentationT.toNaturalPresentation {W : WorkingScheme K S} {Tm : TermTemplate K S}
    {fs : Tm.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentationT W Tm fs Adm) :
    NaturalPresentation (W.withTemplate Tm) fs Adm where
  adm_mono := N.adm_mono
  adm_padded := N.adm_padded
  pres := N.pres
  e := N.e
  e_edge := N.e_edge
  arrow := N.arrow
  natural := N.natural

variable {W : WorkingScheme K S} {Tm : TermTemplate K S} {fs : Tm.FiniteSupport}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}


end
end AEC.General
