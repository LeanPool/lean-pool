/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralTheorem6Part10Scheme

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:585-588
- step: the levels of Claim 11.11 are refined so that same-level tied free lifts (Theorem 6.10)
  exist.
- excerpt: aec.tex 2773 "We use the refinements of the eligible levels required in Section 6.";
  4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and
  dominated-hull results are then available for G_L."
- note: REPAIR OF STUB DECOMPOSITION (Dec 14). `infra_11_11_product_pos` took an arbitrary tail
  `T`, but realizing a product "successively by free lifts" needs the free lifts of Theorem 6.10 to
  exist at the level, which `general_theorem_6_10_scheme` gives only on its own refined subclass.
  `TiedLiftLevels W T` is that existence clause at one level; `infra_11_11_pp_levels` refines any
  eligible subclass to one where it holds, and `infra_11_11_remaining` chooses its levels inside
  it. No paper statement changes.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level existence of tied free lifts (Theorem 6.10) at every level of `T`
(at equal levels `General.IsTiedFreeMixed` is `General.IsTiedFree`). -/
def TiedLiftLevels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (T : Set Cardinal.{u}) : Prop :=
  ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (_hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hμ A),
    p.ν = μ → #p.idx < μ →
    ∃ (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧ General.IsTiedFree f p qB eB


/-- Every eligible subclass refines to one carrying same-level tied free lifts. -/
theorem infra_11_11_pp_levels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ TiedLiftLevels W T' := by
  obtain ⟨T', h, H, -⟩ := general_theorem_6_10_scheme W hW T hT
  refine ⟨T', h, fun μ hμ hμe A B f hf p hp hc => ?_⟩
  obtain ⟨qB, eB, h1, -, h2⟩ := H μ μ hμ hμ hμe hμe le_rfl f hf p hp hc
  exact ⟨qB, eB, h1, h2⟩

end
end AEC
