/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sLocal
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sCfProject

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: each finite sublist of the mark stays tied free at the union of the chain
- excerpt: aec.tex 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free
  evaluations at the proper stages persist at the union by local character and transitivity."
- note: piece of `infra_713s_continuity`; the chain, arrow and lift are those of Definition 7.7
  (`General.SatisfiesContinuityTied`), at the levels of the closure tail that are also in the
  output class `T`. Interpretation (statement, Dec 8): aec.tex 2928 Definition 7.7 holds "at every
  sufficiently closed eligible level to which p is freely lifted", and 2938 "This is a direct
  application of Proposition 6.13": the chain level `µ'` is read as sufficiently closed for
  Proposition 6.13 as well (`µ' ∈ T`); Definition 7.7's tail is existential
  (`SatisfiesContinuityTied`: `∃ T ⊆ Cl.tail`), and `infra_713s_continuity` chooses it inside `T`.
- proof: for a finite injective selection `ix`, the stage hypotheses project to the selected
  coordinates (`infra_713s_cf_project`, aec.tex 3075 "The finite projections of a free lift are
  the free lifts of the finite projections"); local character (`infra_613s_local`, Prop 6.13)
  gives a stage `X_i` from which the selection is free over the union; transitivity
  (`infra_613s_trans`) gives freeness from `X_0`. Port of `infra_713_finite_continuity_level`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finite sublists of the mark are tied free over the union of a Definition 7.7 chain.

Interpretation (statement): the chain level `µ'` lies in the output class `T` as well as in the
closure tail (aec.tex 2928 "at every sufficiently closed eligible level", 2938 "a direct
application of Proposition 6.13"). -/
theorem infra_713s_cont_finite {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
      ∀ μ' (hμ' : μ' ∈ W.eligible), μ' ∈ Cl.tail → μ' ∈ T → μ ≤ μ' →
      ∀ (C' : General.SameLevelChain W hμ')
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
        (_hg : W.permitted (X := X) (Y := C'.obj 0 C'.hlim.1) g)
        (b : TupleOver K S W hμ' C'.unionObj) (e : L.whole.idx ≃ b.idx),
        b.ν = μ' →
        General.IsTiedFreeMixed g L.whole
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
        (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
          General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
            (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
            (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
        (∀ (ι : Type u) [Finite ι] (ix : ι → b.idx), Function.Injective ix →
          General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
            ((b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).reindex ix)
            (b.reindex ix) (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hpr⟩ := infra_713s_cf_project W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ _ hμ X L _ _ _ hPI hsz μ' hμ' _ hμ'T hle C' g hg b e hb ht hst ι _ ix hix
  have hμ'inf : ℵ₀ ≤ μ' := W.eligible_infinite μ' hμ'
  have hιω : #ι < ℵ₀ := Cardinal.lt_aleph0_of_finite ι
  have hbidx : #b.idx < μ' := by
    have h0 : #b.idx = #(Σ i, L.indexAt i) := (Cardinal.mk_congr e).symm
    rw [h0]
    exact hsz.trans_le hle
  have hcof : ℵ₀ ≤ C'.δ.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr C'.hlim.2)
  -- the stage hypotheses, read on the selected coordinates
  have hAll : ∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        ((b.reindex ix).restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) :=
    fun i hi => Hpr μ' hμ'T.2 hμ' _ (C'.le_arrow C'.hlim.1 hi bot_le)
      (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
      (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) hb hbidx hb
      (hst i hi) ix hix
  -- local character: free over the union from some stage
  obtain ⟨i, hi, hF⟩ := Hloc μ' hμ'T.1 hμ' C' (b.reindex ix) hb (hιω.trans_le hμ'inf)
    (hιω.trans_le hcof)
  have hzero : (0 : Ordinal.{u}) ≤ i := bot_le
  have hA : General.IsTiedFree (C'.le C'.hlim.1 hi hzero)
      ((((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))).restrict
        (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero))
      ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
    have hc := C'.toUnion_comp C'.hlim.1 hi hzero
    have key : ∀ (h : SystemArrow K S (W.asSystem hμ' (C'.obj 0 C'.hlim.1))
        (W.asSystem hμ' C'.unionObj)) (hh : W.permitted (X := C'.obj 0 C'.hlim.1)
        (Y := C'.unionObj) h),
        SystemArrow.comp (C'.le C'.hlim.1 hi hzero) (C'.toUnion i hi) = h →
        General.IsTiedFree (C'.le C'.hlim.1 hi hzero) ((b.reindex ix).restrict h hh)
          ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) →
        General.IsTiedFree (C'.le C'.hlim.1 hi hzero)
          ((((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))).restrict
            (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero))
          ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))
          (Equiv.refl _) := by
      intro h hh heq H
      subst heq
      exact H
    exact key _ _ hc (hAll i hi)
  -- transitivity: free from `X_0`
  have htrans := infra_613s_trans hW (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero)
    (C'.toUnion i hi) (C'.toUnion_arrow i hi) (b.reindex ix) hA hF
  have hcongr : ∀ (h : SystemArrow K S (W.asSystem hμ' (C'.obj 0 C'.hlim.1))
      (W.asSystem hμ' C'.unionObj)) (hh : W.permitted (X := C'.obj 0 C'.hlim.1)
      (Y := C'.unionObj) h),
      SystemArrow.comp (C'.le C'.hlim.1 hi hzero) (C'.toUnion i hi) = h →
      General.IsTiedFree h ((b.reindex ix).restrict h hh) (b.reindex ix) (Equiv.refl _) := by
    intro h hh heq
    subst heq
    exact htrans
  have hfin := hcongr (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)
    (C'.toUnion_comp C'.hlim.1 hi hzero)
  exact hfin

end
end AEC
