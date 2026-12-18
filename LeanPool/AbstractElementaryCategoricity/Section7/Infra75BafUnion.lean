/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75MatchChain
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75EquivFamilyIso
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF

/-!
# Hole tip `infra_75_baf_union`

At a level of countable cofinality, alternating the forth and back steps exhausts both
objects. Each vertex of the covered chain is a language isomorphism, and the working-package
criterion assembles those isomorphisms into the system isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem CoveredChain.vertexEquiv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    {incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂)}
    {bIdx : Type u}
    {b : bIdx → Occurrence K S (W.asSystem hμ Y)}
    {b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)}
    (C : CoveredChain W incl incl₂ b b₂) (v : S.Vertex) :
    ∃ e : ((W.asSystem hμ Y).obj v).carrier ≃[K.τ] ((W.asSystem hμ Y₂).obj v).carrier,
      ∀ n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
        p ∈ C.R v n → e p.1 = p.2 :=
  exists_equiv_of_commonDomain_chain (C.R v) (C.mono v) (C.cd v) (C.tot v) (C.surj v)

theorem infra_75_baf_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT) :
    ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx < μ → AllDominated incl hincl bIdx b →
      ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
          W.IsStructIso (X := Y) (Y := Y₂) φ ∧
          SystemArrow.comp incl φ = incl₂ ∧
          ∀ i, φ.mapOcc (b i) = b₂ i := by
  classical
  intro μ hμT X Y incl hincl bIdx b hb hAll Y₂ incl₂ hincl₂ b₂ hAll₂ hGal
  obtain ⟨C⟩ :=
    infra_75_match_chain W hW T hT hcof hforth hback hμT (X := X) (Y := Y) (Y₂ := Y₂)
      incl hincl incl₂ hincl₂ (bIdx := bIdx) b b₂ hb hAll hAll₂ hGal
  let e : (v : S.Vertex) → ((W.asSystem _ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem _ Y₂).obj v).carrier :=
    fun v => Classical.choose (C.vertexEquiv v)
  have he : ∀ v n (p : ((W.asSystem _ Y).obj v).carrier × ((W.asSystem _ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2 :=
    fun v => Classical.choose_spec (C.vertexEquiv v)
  exact infra_75_equiv_family_iso W hW hiso incl hincl incl₂ hincl₂ b b₂ C e he

end
end AEC
