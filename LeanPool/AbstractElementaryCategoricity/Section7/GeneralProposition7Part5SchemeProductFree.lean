/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sPfTests
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sPfProduct
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sPfProject

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: Proposition 7.5 (3) for every working scheme
- excerpt: aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with b over X,
  then tp(x/Y) is free from X."; proof 2904 "For the third assertion, use symmetry and the
  definition of product to choose a model W ≥ X containing x over which b is free from X. ... The
  testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- note: general-scheme form of `general_75_product_free` (single-model). "Sufficiently closed" is
  an eligible subclass of the Convention 5.3 class `T5`. Used by `infra_11_12_fb_dominated`
  (aec.tex 4534 "Domination of U over X + d now makes tp(a_n/U) free from X"). Interpretation, not
  a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.5 (3), arbitrary working scheme.** If `Y` is all-dominated over `X + b`
and, in an actual coupling (a tuple `x` hosted at the level of `Y`), the bounded `x` has the
(tied) product with `b` over `X`, then `tp(x/Y)` is tied free from `X`. -/
theorem general_proposition_7_5_scheme_product_free {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X Y : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)),
        #bIdx < μ → AllDominated f hf bIdx b →
      ∀ x : TupleOver K S W hμ Y, x.ν = μ → #x.idx < μ →
        General.IsProductTied (x.restrict f hf) (General.infra75MarkOver f hf x b)
          (General.infra75JointOver f hf x b) (Equiv.refl _) →
        General.IsTiedFreeMixed f (x.restrict f hf) x (Equiv.refl _) := by
  obtain ⟨T1, h1, Htest⟩ := infra_75s_pf_tests W hW T5 hT5
  obtain ⟨T2, h2, Hprod⟩ := infra_75s_pf_product W hW T5 hT5
  obtain ⟨T3, h3, Hproj⟩ := infra_75s_pf_project W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y f hf bIdx b hb hAll x hxν hxμ hprod
  obtain ⟨τ0, hτ0, ht⟩ := Htest μ m1 hμ #x.idx hxμ
  have hP := fun {β : Type u} => @Hprod μ m2 hμ X Y f hf bIdx b hb hAll x hxν hxμ hprod β
  have hE := Hproj μ m3 hμ f hf b hb hAll x hxν hxμ hprod hP
  exact ht f hf x hxν le_rfl (fun qB eB hqB hT {β} Z hβ => hE qB eB hqB hT Z (hβ.trans_lt hτ0))

end
end AEC
