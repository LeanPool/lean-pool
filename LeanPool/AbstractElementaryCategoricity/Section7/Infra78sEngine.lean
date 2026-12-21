/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEnLevels
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEnSeed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEnBuild

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: engine instantiation — the levels ρ, κ, the seed and the recursion producing the matrix
- excerpt: aec.tex 2938-2981 "Choose a much larger eligible level κ and a cardinal ρ such that
  λ < ρ = ρ^λ, ρ^+ < κ. ... Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p. We construct continuous pairs
  X_i ≤ Y_i (i ≤ ρ^+) at level κ ... At successor stages, process all at-most-λ lists in the
  current parameter sets ... At any such stage, if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3 ... At limits use the working
  scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_pair`; general-scheme counterpart of the single-model
  `infra78PairMatrix` / `infra_78_matrix_operators` / `infra_78_rc_*` (MatrixEngine,
  MatrixOperators, RnextClosure, RecursionOutputs). κ is chosen in the given eligible subclass T'
  (Section 7 preamble, aec.tex 2802: "every larger auxiliary sufficiently closed level below is
  chosen in its unbounded refined subclass"). Assembled (Dec 8) from `infra_78s_en_levels` (ρ, κ),
  `infra_78s_en_seed` (X_0, Y_0, b) and `infra_78s_en_build` (the recursion).
- interpretation (Dec 8): added the hypothesis `p.ν = λ` (p is at X's level), already a hypothesis
  of
  `infra_78s_pair` and `general_proposition_7_8_scheme` (2802 "All objects and extensions in a
  displayed
  type are at one eligible level"); used for the free lift of the seed.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Engine instantiation.** The matrix exists, with closure requirements 1, 2 and the successor
dichotomy at every stage of cofinality `> λ`. -/
theorem infra_78s_engine {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, EligibleSubclass T5 T' →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ seq : ApproximationSequence p,
        ∃ (ρ κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧
          Order.succ ρ < κ ∧
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, μ < General.stageCof78 i → M.Req1 i ∧ M.Req2 i ∧ M.Dich i := by
  obtain ⟨Ts, hs, Hs⟩ := infra_78s_en_seed W hW T5 hT5
  obtain ⟨Tb, hb, Hb⟩ := infra_78s_en_build W hW T5 hT5 Cl
  refine ⟨Ts ∩ Tb, hs.inter hb, ?_⟩
  rintro T' hT' μ ⟨ms, mb⟩ hμ X p θ hθ hθμ hp hpν seq
  have hidx : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (hθ.trans hθμ.le)
    · exact hle.trans_lt hθμ
  -- "Choose a much larger eligible level κ and a cardinal ρ such that λ < ρ = ρ^λ, ρ^+ < κ."
  -- aec.tex 2946 "Choose a much larger eligible level κ": κ is chosen after `p`, so for a bounded
  -- mark also inside the refined class on which `p` satisfies Definition 7.7 (2928 "at every
  -- sufficiently closed eligible level"; REPAIR OF STUB DECOMPOSITION)
  obtain ⟨Tq, hTq, Hq⟩ : ∃ Tq, EligibleSubclass T5 Tq ∧ ∀ κ (hκ : κ ∈ W.eligible), κ ∈ Tq →
      μ ≤ κ → (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) := by
    rcases hp with hfin | ⟨hle, T, hT, hTE, -, H⟩
    · exact ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, fun _ _ _ _ => Or.inl hfin⟩
    · exact ⟨T, hTE, fun κ hκ hκT hμκ => Or.inr ⟨hle, H κ hκT hμκ⟩⟩
  have hT'' : EligibleSubclass T5 (T' ∩ (Ts ∩ Tb) ∩ Tq) := (hT'.inter (hs.inter hb)).inter hTq
  obtain ⟨ρ, κ, ⟨⟨kT', ks, kb⟩, kq⟩, hμρ, hpow, hρκ⟩ :=
    infra_78s_en_levels (T' ∩ (Ts ∩ Tb) ∩ Tq) hT''.2.1 μ (hθ.trans hθμ.le)
  have hκ : κ ∈ W.eligible := hT5.1 (hT'.1 kT')
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  -- "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a
  -- realization b of the free lift of p."
  obtain ⟨X0, Y0, ι0, hι0, j0, hj0, b0, hgal, htied⟩ := Hs μ κ ms ks hμκ hμ hκ X p hidx hpν
  obtain ⟨M, hM⟩ := Hb μ κ ρ mb kb hμ hκ hμρ hpow hρκ X p θ hθ hθμ (Hq κ hκ kq hμκ.le) hpν seq X0
    Y0 ι0 hι0 j0 hj0
    b0 hgal htied
  exact ⟨ρ, κ, hκ, kT', hμρ, hpow, hρκ, M, hM⟩

end
end AEC
