/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75MatchSchedule

/-!
# Hole tip `infra_75_match_chain`

A Galois-matched schedule covers both objects, the base arrow, and the bounded data, and
its one-step arrow images make the union a covered chain.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_match_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T)
    {X Y Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    Nonempty (CoveredChain W (hμ := EligibleSubclass.mem_source hT hμT) incl incl₂ b b₂) := by
  obtain ⟨M⟩ :=
    infra_75_match_schedule W _hW T hT hcof hforth hback hμT incl hincl incl₂ hincl₂ b b₂
      _hb hAll hAll₂ hGal
  exact ⟨M.toCoveredChain⟩

end
end AEC
