/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84EmbedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Cor67General
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84StripIso

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Embed V into A_{H'} over A, and A_{H'} into C over V.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Transport a universal-strip square across presentation isomorphisms without losing its
commutation with the chosen template arrow. -/
theorem infra84_embed_triangle_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {N N' M A A' V : SystemObject K S}
    (p : SystemArrow K S N M) (hp : ∀ v, Function.Surjective (p.onVertex v))
    (q : SystemArrow K S M A) (step : SystemArrow K S A A')
    (k₀ : SystemArrow K S N A) (k₁ : SystemArrow K S N' A')
    (u : SystemArrow K S N N')
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S M V) (g : SystemArrow K S V N')
    (hstrip : SystemArrow.comp (SystemArrow.comp p iAV) g = u) :
    SystemArrow.comp iAV (SystemArrow.comp g k₁) =
      SystemArrow.comp q step := by
  have hcancel : SystemArrow.comp p (SystemArrow.comp iAV (SystemArrow.comp g k₁)) =
      SystemArrow.comp p (SystemArrow.comp q step) := by
    apply SystemArrow.ext
    intro v
    ext x
    have hstripV := congrArg (fun a => a.onVertex v x) hstrip
    have hstepV := congrArg (fun a => a.onVertex v x) hstep
    have hpk₀V := congrArg (fun a => a.onVertex v x) hpk₀
    change k₁.onVertex v (g.onVertex v (iAV.onVertex v (p.onVertex v x))) =
      step.onVertex v (q.onVertex v (p.onVertex v x))
    have hstripV' : g.onVertex v (iAV.onVertex v (p.onVertex v x)) =
        u.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstripV
    have hstepV' : step.onVertex v (k₀.onVertex v x) =
        k₁.onVertex v (u.onVertex v x) := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstepV
    have hpk₀V' : q.onVertex v (p.onVertex v x) = k₀.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hpk₀V
    calc
      _ = k₁.onVertex v (u.onVertex v x) := congrArg (k₁.onVertex v) hstripV'
      _ = step.onVertex v (k₀.onVertex v x) := hstepV'.symm
      _ = step.onVertex v (q.onVertex v (p.onVertex v x)) :=
        congrArg (step.onVertex v) hpk₀V'.symm
  apply SystemArrow.ext
  intro v
  ext x
  obtain ⟨y, hy⟩ := hp v x
  have hx := congrArg (fun a => a.onVertex v y) hcancel
  simpa [SystemArrow.comp, Language.Embedding.comp_apply, hy] using hx

/-- Apply Proposition 6.15 to a presentation isomorphic to the chosen base, then transport its
embedding along a target presentation map that commutes with the chosen template step. -/
theorem infra84_built_embed_aligned {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W)
    {R : Set Cardinal.{u}} (TT : Infra72TestingTail W R)
    {ν : Cardinal.{u}} (hνT : ν ∈ TT.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν)
    (M V : W.Object ν hν)
    {νA νA' : Cardinal.{u}} {hA : νA ∈ W.eligible} {hA' : νA' ∈ W.eligible}
    (A : W.Object νA hA) (A' : W.Object νA' hA')
    (p : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν M))
    (hp : ∀ v, Function.Bijective (p.onVertex v))
    (hpPerm : W.permitted (X := TT.N.pres hν J hJ) (Y := M) p)
    (q : SystemArrow K S (W.asSystem hν M) (W.asSystem hA A))
    (step : SystemArrow K S (W.asSystem hA A) (W.asSystem hA' A'))
    (k₀ : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hA A))
    (k₁ : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp))
      (W.asSystem hA' A'))
    (hk₁ : W.permitted
      (X := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) (Y := A') k₁)
    (u : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν J hJ))
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)))
    (_hu : W.permitted
      (X := TT.N.pres hν J hJ)
      (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) u)
    (huN : ∀ v x, u.onVertex v ((TT.N.e hν J hJ v) x) =
      (TT.N.e hν (stripAppend J (RetFiber ν)) hJp v)
        ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x))
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S (W.asSystem hν M) (W.asSystem hν V))
    (hiAV : W.permitted (X := M) (Y := V) iAV) :
    ∃ emb : SystemArrow K S (W.asSystem hν V) (W.asSystem hA' A'),
      W.permitted (X := V) (Y := A') emb ∧
      SystemArrow.comp iAV emb = SystemArrow.comp q step := by
  let f := SystemArrow.comp p iAV
  have hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f :=
    W.comp p iAV hpPerm hiAV
  obtain ⟨g, hg, hgN⟩ := infra_67s_strip_embed_core hW TT hνT hν J hJ hJp V f hf
  have hstrip : SystemArrow.comp f g = u := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, hx⟩ := (TT.N.e hν J hJ v).surjective y
    have h1 := hgN v x
    have h2 := huN v x
    rw [← hx]
    change g.onVertex v (f.onVertex v ((TT.N.e hν J hJ v) x)) =
      u.onVertex v ((TT.N.e hν J hJ v) x)
    rw [h1, h2]
  let emb := SystemArrow.comp g k₁
  have hemb : W.permitted (X := V) (Y := A') emb := W.comp g k₁ hg hk₁
  have htriangle := infra84_embed_triangle_transport p (fun v => (hp v).2)
    q step k₀ k₁ u hpk₀ hstep
    iAV g hstrip
  exact ⟨emb, hemb, htriangle⟩


end
end AEC
