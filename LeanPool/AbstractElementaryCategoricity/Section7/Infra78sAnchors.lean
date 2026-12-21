/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the anchor list I_p
- excerpt: aec.tex 2938 "Fix a bounded approximation list I_p in X which determines p at a
  sufficient testing arity."
- note: piece of `infra_78s_pair`. "determines p at a sufficient testing arity" is
  `General.Determines78`: diagrams over queries of size at most the list's test size determine
  the type. Proof: Lemma 6.9 for any scheme (`infra_69s_exists_seq`) at the test size
  `g(|p| + ℵ₀)` of Theorem 6.6's testing bound (`infra_72_differing_test`, aec.tex 2643), as in
  `infra_610s_unique`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The anchors `I_p`: an approximation sequence for `p` determining `p`. -/
theorem infra_78s_anchors {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ → #p.idx ≤ θ → p.ν = μ →
        ∃ seq : ApproximationSequence p, General.Determines78 seq := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, H9⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9, tail.subclass.inter h9, ?_⟩
  rintro μ ⟨hμT, m9⟩ hμ X p θ hθ hθμ hpθ hpν
  have hidx : #p.idx < μ := hpθ.trans_lt hθμ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hτ0 : tail.g (max (#p.idx) ℵ₀) < μ :=
    (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hidx hμ0)
  obtain ⟨seq, hlo, hlong, hτμ, -⟩ := H9 μ m9 hμ p hpν hidx _ hτ0
  refine ⟨seq, hτμ, hlong, fun q e hq hagree => ?_⟩
  -- Theorem 6.6 at `μ` (aec.tex 2643): otherwise a query of size at most `g(|p| + ℵ₀)` in `X`
  -- separates the two types
  by_contra hne
  obtain ⟨β, Z, hβ, hnot⟩ := infra_72_differing_test hW tail hμT p q (Equiv.refl _) e.symm hpν hq
    hidx hne
  apply hnot
  have h := hagree Z (hβ.trans hlo)
  convert h using 1
  funext t
  cases t <;> rfl

end
end AEC
