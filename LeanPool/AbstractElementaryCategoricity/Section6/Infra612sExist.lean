/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: existence of `p ⊗ q`
- excerpt: aec.tex 2733 "For bounded types p(x), q(y) over A, realize p in an extension B ≥ A and
  then realize q^B in a further extension."
- proof: realize p by itself and q^B by its tied free lift along `p.incl` (`infra_610s_exist`,
  Theorem 6.10); the joint is `p.join y`.
- note: any-scheme port of the single-model `infra_612_tied_exists`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): existence of `p ⊗ q`.** -/
theorem infra_612s_exist {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∃ (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
          General.IsProductTied p q joint e) := by
  obtain ⟨U, hU, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨U, hU, ?_⟩
  intro μ hμT hμ A p q hp hq hpμ hqμ
  have hpT : p.ν ∈ U := by rw [hp]; exact hμT
  obtain ⟨y, ey, -, -, hT⟩ :=
    Hex μ p.ν hμT hpT hμ p.hν hp.ge p.incl p.incl_arrow q hq hqμ
  refine ⟨p.join y, Equiv.sumCongr (Equiv.refl p.idx) ey, p, Equiv.refl _,
    SameGaloisType.refl p, y, ey, hT, ?_⟩
  have h : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
      (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
    Equiv.symm_trans_self _
  exact h ▸ SameGaloisType.refl (p.join y)

end
end AEC
