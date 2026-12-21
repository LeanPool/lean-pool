/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sStFree
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sStFodor
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sTiedReindex

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: stage choice — some stage of cofinality > λ has all required lists isolated
- excerpt: aec.tex 2977-2985 "This process must reach an indicated stage at which every list in
  the second closure requirement is isolated jointly with b. Suppose not, and choose a failing list
  d_i at every stage with cf(i) > λ. The set of these stages is stationary in the regular cardinal
  ρ^+. ... Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ...
  Consequently one fixed list d witnesses nonfree extensions at stationarily many stages. In the
  final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free
  from some X_j. Its restrictions at every later successor are then free from their preceding
  base, contradicting the chosen stationarily many nonfree extensions. Fix a stage i at which all
  the required lists are isolated."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolated_stage`
  (IsolatedStage.lean, MixedDescent.lean: Fodor, stationary fixed list). The levels κ of the
  local-character step form an eligible subclass of T5. Assembled (Dec 8) from
  `infra_78s_st_fodor` (one fixed list on a stationary set), `infra_78s_st_free` (local character
  in the final union) and `infra_78s_tied_reindex`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Stage choice.** -/
theorem infra_78s_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X), #p.idx < μ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ),
          (∀ i, μ < General.stageCof78 i → M.Dich i) →
          ∃ i, μ < General.stageCof78 i ∧ M.Isolated i := by
  obtain ⟨Tf, hf, Hf⟩ := infra_78s_st_free W hW T5 hT5
  refine ⟨Tf, hf, ?_⟩
  intro μ κ ρ hμ hκ hκT hμ0 hμρ hpow hρκ X p hp seq M hD
  by_contra hcon
  push Not at hcon
  -- "Suppose not, and choose a failing list d_i at every stage with cf(i) > λ."
  have hfail : ∀ i, μ < General.stageCof78 i →
      ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
        (∀ a, d a ∈ M.Sb i) ∧
        ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
          ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
            (M.stX i k hk.le) (M.stX_arrow i k hk.le))
          (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
          (Equiv.refl _) := by
    intro i hi
    have hn := hcon i hi
    simp only [General.Matrix78.Isolated, not_forall] at hn
    obtain ⟨J, d, hJ, hd, hiso⟩ := hn
    obtain ⟨J', d', hJ', hd', -, k, hk, hnf⟩ := hD i hi ⟨J, d, hJ, hd, hiso⟩
    exact ⟨J', d', hJ', hd', k, hk, hnf⟩
  -- Fodor and `ρ^λ = ρ`: one fixed list on a stationary set.
  obtain ⟨j, T, w, hstat⟩ := infra_78s_st_fodor M hμ0 hμρ hpow
    (fun i J d => ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
          ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
            (M.stX i k hk.le) (M.stX_arrow i k hk.le))
          (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
          (Equiv.refl _)) hfail
  have hcard : #T ≤ μ := (Cardinal.mk_set_le T).trans (Cardinal.mk_ord_toType μ).le
  -- "Local character makes its type free from some X_j."
  obtain ⟨jstar, hjs⟩ := Hf μ κ ρ hμ hκ hκT hμ0 hμρ hρκ X p seq M hp j w hcard
  obtain ⟨i, ⟨hji, -, J, e, k, hk, hnf⟩, hi⟩ := infra_78_stationary_unbounded hstat (max j jstar)
  -- "Its restrictions at every later successor are then free from their preceding base"
  apply hnf
  have hfree := hjs i k hji ((le_max_right _ _).trans hi) hk.le
  have hidx : #(p.idx ⊕ T) < κ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
    exact Cardinal.add_lt_of_lt (W.eligible_infinite κ hκ) (hp.trans hμκ) (hcard.trans_lt hμκ)
  refine infra_78s_tied_reindex (M.stX i k hk.le) (M.stX_arrow i k hk.le) (M.j k) (M.j_arrow k)
    _ _ (Equiv.sumCongr (Equiv.refl _) e) ?_ hidx hfree
  rintro (a | t)
  · simp only [Function.comp_apply, seqJoint, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_apply]
    rw [M.b_comp j i hji a, ← SystemArrow.mapOcc_comp, M.stY_comp]
  · simp only [Function.comp_apply, seqJoint, Equiv.sumCongr_apply, Sum.map_inr]
    rw [← SystemArrow.mapOcc_comp, M.stY_comp]


end
end AEC
