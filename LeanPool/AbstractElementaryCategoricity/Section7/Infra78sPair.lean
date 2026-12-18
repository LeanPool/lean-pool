/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sAnchors
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sStage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sShrink
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sReturn

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the matrix at a much larger level κ and the shrink to a level-λ pair A ≤ U, with an
  isomorphism X ≃ A carrying p to tp(b/A)
- excerpt: aec.tex 2948-3001 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p. ... Fix a stage i at which all the
  required lists are isolated. ... tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is
  isolated by the choice of i. ... Bounded diagram homogeneity gives an isomorphism A ≃ X carrying
  these anchors to themselves. Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `general_proposition_7_8_scheme`. Pre-decomposed (Dec 8) into `infra_78s_anchors`
  (I_p), `infra_78s_engine` (levels, seed and the matrix of `General.Matrix78`), `infra_78s_stage`
  (the stationary/Fodor stage choice), `infra_78s_shrink` (A ≤ U) and `infra_78s_return`
  (A ≃ X); assembled below.
- interpretation (not a repair): the outer class `T'` from which κ is drawn is an eligible
  subclass of `T5` (it was only assumed unbounded). Section 7 preamble (aec.tex 2802): "every
  larger auxiliary sufficiently closed level below is chosen in its unbounded refined subclass";
  κ must be sufficiently closed for Lemma 6.9 and Proposition 7.3 at level κ ("Lemma 6.9 supplies
  copies of each top list in the current base", "apply Proposition 7.3"), and the only caller
  (`general_proposition_7_8_scheme`) passes the eligible subclass of `infra_79s_mixed_76`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The output of the matrix and shrinking steps of Proposition 7.8: at a level `κ` of any given
unbounded class, `X_i ≤ Y_i`, and a level-`λ` pair `A ≤ U` inside it with `X ≃ A` carrying `p` to
`tp(b/A)`; every `(b, c)` with `|c| ≤ θ` from `U` has an isolated tied-free lift to `X_i`. -/
theorem infra_78s_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, EligibleSubclass T5 T' →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ ≤ κ ∧
        ∃ (A U : W.Object μ hμ) (Xi Yi : W.Object κ hκ)
          (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
          (hφ : W.IsStructIso (X := X) (Y := A) φ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
          (hfa : W.permitted (X := A) (Y := Xi) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
          (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
          (hj : W.permitted (X := Xi) (Y := Yi) j)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa j ∧
          SameGaloisType p (asTuple (SystemArrow.comp φ incl)
            (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
            SameGaloisType (asTuple incl hincl (seqJoint b c))
              ((asTuple j hj (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
              (Equiv.refl _) (Equiv.refl _) ∧
            General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  obtain ⟨Ta, ha, Ha⟩ := infra_78s_anchors W hW T5 hT5 Cl
  obtain ⟨Te, he, He⟩ := infra_78s_engine W hW T5 hT5 Cl
  obtain ⟨Ts, hs, Hs⟩ := infra_78s_stage W hW T5 hT5 Cl
  obtain ⟨Tk, hk, Hk⟩ := infra_78s_shrink W hW T5 hT5 Cl
  obtain ⟨Tr, hr, Hr⟩ := infra_78s_return W hW T5 hT5 Cl
  refine ⟨Ta ∩ Te ∩ Tk ∩ Tr, ((ha.inter he).inter hk).inter hr, ?_⟩
  rintro T' hT' μ ⟨⟨⟨ma, me⟩, mk⟩, mr⟩ hμ X p θ hθ hθμ hp hpν
  have hpθ : #p.idx ≤ θ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).le.trans hθ
    · exact hle
  -- "Fix a bounded approximation list I_p in X which determines p at a sufficient testing arity."
  obtain ⟨seq, hdet⟩ := Ha μ ma hμ X p θ hθ hθμ hpθ hpν
  -- levels, seed and the matrix
  obtain ⟨ρ, κ, hκ, ⟨kT', ks⟩, hμρ, hpow, hρκ, M, hM⟩ :=
    He (T' ∩ Ts) (hT'.inter hs) μ me hμ X p θ hθ hθμ hp hpν seq
  -- "Fix a stage i at which all the required lists are isolated."
  obtain ⟨i, hi, hiso⟩ := Hs μ κ ρ hμ hκ ks (W.eligible_infinite μ hμ) hμρ hpow hρκ X p
    (hpθ.trans_lt hθμ) seq M (fun i h => (hM i h).2.2)
  -- "We next shrink"
  obtain ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hb, hall⟩ :=
    Hk μ mk κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi (hM i hi).1 (hM i hi).2.1 hiso
  have hμκ : μ ≤ κ := hμρ.le.trans ((Order.le_succ ρ).trans hρκ.le)
  -- "Bounded diagram homogeneity gives an isomorphism A ≃ X ... carries tp(b/A) to p."
  obtain ⟨φ, hφ, hgal⟩ := Hr μ mr κ ρ hμ hκ hμκ X p θ hθ hθμ hpθ hpν seq hdet M i A U incl hincl
    fa hfa fu hfu b hsq hanch hb
  exact ⟨κ, hκ, kT', hμκ, A, U, M.Xs i, M.Ys i, φ, hφ, incl, hincl, fa, hfa, fu, M.j i,
    M.j_arrow i, b, hsq, hgal, hall⟩

end
end AEC
