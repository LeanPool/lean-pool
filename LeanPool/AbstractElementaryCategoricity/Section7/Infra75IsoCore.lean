/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Forth
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Back
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75BafUnion

/-!
# Hole tip `infra_75_iso_core`

The back-and-forth of Proposition 7.5(2). Eligible subclasses contain a subclass of
countable cofinality. On that subclass the forth and back steps are available, and their
union is the isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_iso_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : EligibleSubclass W.eligible T,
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
  let Tω : Set Cardinal.{u} := {μ ∈ W.eligible | Ordinal.cof μ.ord = ℵ₀}
  have hω : EligibleSubclass W.eligible Tω := EligibleSubclass.countableCofinality hElig
  obtain ⟨Tf, hEf, hforth⟩ := infra_75_forth W _hW Tω hω
  have hEfW : EligibleSubclass W.eligible Tf := EligibleSubclass.trans hEf hω
  obtain ⟨Tb, hEb, hback⟩ := infra_75_back W _hW Tf hEfW
  have hEbW : EligibleSubclass W.eligible Tb := EligibleSubclass.trans hEb hEfW
  have hcof : ∀ μ, μ ∈ Tb → Ordinal.cof μ.ord = ℵ₀ := fun μ hμ => (hEf.1 (hEb.1 hμ)).2
  have hforthB : ForthStep W Tb hEbW := by
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d hι hκ hmatch
    exact hforth μ (hEb.1 hμ) incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
  exact ⟨Tb, hEbW, infra_75_baf_union W _hW hiso Tb hEbW hcof hforthB hback⟩

end
end AEC
